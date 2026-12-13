"""Regression tests for protected-branch generated PRs and site publication."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
import unittest


ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS = ROOT / ".github/workflows"
PUBLISH = ROOT / "scripts/publish_sync_pr.sh"
BRANCH = "bot/sync-status"


class WorkflowTests(unittest.TestCase):
    def test_app_tokens_are_restricted_to_main_and_their_own_jobs(self):
        for name, branch in [("sync-status", BRANCH), ("contributors", "bot/sync-contributors")]:
            workflow = (WORKFLOWS / f"{name}.yml").read_text(encoding="utf-8")
            self.assertIn(f"group: main-writeback-{name}\n", workflow)
            self.assertIn("group: main-writeback\n", workflow)
            self.assertIn("environment: generated-sync", workflow)
            self.assertIn("github.ref == 'refs/heads/main'", workflow)
            self.assertIn("persist-credentials: false", workflow)
            self.assertIn("secrets.SYNC_APP_PRIVATE_KEY", workflow)
            self.assertIn("GH_TOKEN: ${{ steps.app.outputs.token }}", workflow)
            self.assertIn(f"bash scripts/publish_sync_pr.sh {branch}", workflow)
            self.assertNotIn("PAGES_APP_PRIVATE_KEY", workflow)
            self.assertNotIn("HEAD:main", workflow)
        website = (WORKFLOWS / "publish-community.yml").read_text(encoding="utf-8")
        self.assertIn("push:\n    branches: [main]", website)
        self.assertIn("environment: generated-sync", website)
        self.assertIn("secrets.PAGES_APP_PRIVATE_KEY", website)
        self.assertIn("repositories: lean-cn-law.github.io", website)
        self.assertIn("permission-actions: write", website)
        self.assertNotIn("SYNC_APP_PRIVATE_KEY", website)
        self.assertNotIn("actions/checkout", website)


@unittest.skipUnless(os.name == "posix" and shutil.which("bash"), "GitHub Linux runner")
class RollingPRTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        self.env = dict(os.environ, GITHUB_REPOSITORY="org/repo", GH_TOKEN="test",
                        APP_SLUG="sync", GITHUB_STEP_SUMMARY="summary",
                        PATH=f"{self.repo}:{os.environ['PATH']}")
        gh = self.repo / "gh"
        gh.write_text("""#!/usr/bin/env bash
echo "$*" >> calls
case "$*" in
  'api users/'*) echo 42 ;;
  'api repos/org/repo/pulls?'*) echo "$OPEN_PR" ;;
  'api --method POST repos/org/repo/pulls '*) echo 7 ;;
  'api repos/org/repo/pulls/7 '*) echo false ;;
  'pr merge 7 '*) exit 0 ;;
  *) exit 1 ;;
esac
""", encoding="utf-8")
        gh.chmod(0o700)
        self.git("init", "-q", "-b", "main")
        self.git("init", "--bare", "-q", "remote")
        self.git("remote", "add", "origin", str(self.repo / "remote"))
        self.git("-c", "user.name=test", "-c", "user.email=test@example.com",
                 "commit", "-qm", "base", "--allow-empty")
        self.base = self.git("rev-parse", "HEAD")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def publish(self, content, **env):
        self.git("checkout", "-q", "--detach", self.base)
        (self.repo / "README.md").write_text(content, encoding="utf-8")
        self.git("add", "--", "README.md")
        return subprocess.run(["bash", str(PUBLISH), BRANCH], cwd=self.repo,
                              env={**self.env, **env}, text=True, capture_output=True)

    def test_same_snapshot_keeps_checked_sha_and_new_content_rechecks(self):
        pr = "7\tsync[bot]\torg/repo\tfalse"
        first = self.publish("one", GIT_COMMITTER_DATE="2025-01-01T01:00:00Z")
        self.assertEqual(first.returncode, 0, first.stderr)
        sha = self.git("--git-dir=remote", "rev-parse", BRANCH)
        same = self.publish("one", OPEN_PR=pr, GIT_COMMITTER_DATE="2025-01-01T02:00:00Z")
        self.assertEqual(same.returncode, 0, same.stderr)
        self.assertNotEqual(sha, self.git("rev-parse", "HEAD"))
        self.assertEqual(sha, self.git("--git-dir=remote", "rev-parse", BRANCH))
        changed = self.publish("two", OPEN_PR=pr)
        self.assertEqual(changed.returncode, 0, changed.stderr)
        new = self.git("--git-dir=remote", "rev-parse", BRANCH)
        self.assertNotEqual(sha, new)
        calls = (self.repo / "calls").read_text(encoding="utf-8")
        self.assertEqual(calls.count("--method POST"), 1)
        self.assertEqual(calls.count(f"--match-head-commit {sha}"), 2)
        self.assertIn(f"--match-head-commit {new}", calls)

    def test_untrusted_or_draft_pr_is_left_untouched(self):
        for row in ["7\tother\torg/repo\tfalse", "7\tsync[bot]\tfork/repo\tfalse",
                    "7\tsync[bot]\torg/repo\ttrue"]:
            result = self.publish("one", OPEN_PR=row)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(self.git("ls-remote", "origin"), "")

    def test_failed_deployment_is_reported(self):
        workflow = (WORKFLOWS / "publish-community.yml").read_text(encoding="utf-8")
        script = textwrap.dedent(workflow.split("run: |\n")[-1])
        stub = 'gh() { if [[ "$*" == *dispatches* ]]; then echo 42; else echo "$RESULT"; fi; }\n'
        for result, expected in [("success", 0), ("failure", 1), ("cancelled", 1)]:
            run = subprocess.run(["bash", "-ec", stub + script], cwd=self.repo,
                                 env={**self.env, "RESULT": result}, capture_output=True)
            self.assertEqual(run.returncode, expected, run.stderr)
