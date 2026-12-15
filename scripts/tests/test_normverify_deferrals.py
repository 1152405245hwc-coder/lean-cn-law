"""NormVerify deferral requires a trusted base and exact model scope."""
from datetime import date
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verification.normverify_deferrals import (APPROVAL_FILE, read_approvals,
    resolve_approvals, scoped_deferral_verdict, select_non_deferred)
from generation.build_norm_verify import complete_article_errors


class DeferralTest(unittest.TestCase):
    def setUp(self):
        self.model = dict(declaration="Fixture.Model.first", module="Fixture.Model",
                          directModel=True, registration="registered", law="fixture", edition="v1",
                          paragraph="1", quotation="甲行为。", normDeferralRequest="review beyond pilot",
                          mappedText=[{"terms":["甲行为"]}])
        self.approval = dict(declaration=self.model["declaration"], reason=self.model["normDeferralRequest"],
                             moduleSha256="a"*64, sourceSha256="b"*64, expires="2026-12-31",
                             review="https://github.com/example/repo/pull/1#issuecomment-1")
        self.sources = {"S": dict(law="fixture",edition="v1",sha256="b"*64)}
        self.today = date(2026,12,14)

    def resolve(self, approval=None, binding=None, digest="a"*64, sources=None, today=None):
        return resolve_approvals([binding or self.model], sources or self.sources,
                                 [] if approval is None else [approval],
                                 lambda _: digest, today or self.today)

    def test_request_does_not_approve_itself(self):
        approved, requested = self.resolve()
        self.assertFalse(approved)
        self.assertIn(self.model["declaration"], requested)

    def test_exact_model_and_evidence_only(self):
        approved, requested = self.resolve(self.approval)
        self.assertIn(self.model["declaration"], approved)
        self.assertFalse(requested)
        for kwargs in [
            {"digest":"c"*64},
            {"binding":dict(self.model, normDeferralRequest="new reason")},
            {"binding":dict(self.model, declaration="Fixture.Model.second")},
            {"sources":{"S":dict(law="fixture",edition="v1",sha256="c"*64)}},
            {"today":date(2027,1,1)},
        ]:
            with self.subTest(kwargs=kwargs):
                self.assertFalse(self.resolve(self.approval, **kwargs)[0])

    def test_new_pr_cannot_approve_itself(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git","-c","user.name=Fixture","-c",
                    "user.email=fixture@example.invalid",*args],cwd=root,text=True,stderr=subprocess.DEVNULL).strip()
            git("init")
            path = root / APPROVAL_FILE
            path.parent.mkdir(parents=True)
            path.write_text("[]")
            git("add",APPROVAL_FILE)
            git("commit","-m","base")
            base = git("rev-parse","HEAD")
            path.write_text(json.dumps([self.approval]))
            git("add",APPROVAL_FILE)
            git("commit","-m","self approval")
            self.assertEqual(read_approvals(root,base),[])
            self.assertEqual(read_approvals(root,"HEAD"),[self.approval])

    def test_only_approved_model_projection_skips(self):
        approved, _ = self.resolve(self.approval)
        checks = [dict(arguments=[dict(declaration=n)]) for n in
                  (self.model["declaration"],"Fixture.Model.second")]
        self.assertEqual(select_non_deferred(checks,approved),checks[1:])

    def test_deferral_does_not_credit_coverage_or_waive_other_scope(self):
        approved, _ = self.resolve(self.approval)
        unit = {"0":"甲行为。乙行为。","1":"甲行为。","2":"乙行为。"}
        base = dict(law="fixture",edition="v1",article=1,suffix=0,owners=["Fixture.Model"],
                    material=6,mapped=6,extracted=6,status="complete",readableRecords=True)
        complete = scoped_deferral_verdict(base,unit,list(approved.values()))
        self.assertEqual(complete["status"],"partial")
        self.assertEqual(complete["preDeferralStatus"],"complete")
        self.assertEqual(complete_article_errors([base],[complete],{"Fixture.Model"}),[])
        first = dict(path="1",quote="甲行为。")
        second = dict(path="2",quote="乙行为。")
        actual = dict(base,status="partial",extracted=0,definiteOmissions=[first,second],
                      unverifiedSourceSpans=[dict(start=0,end=3),dict(start=4,end=7)])
        result = scoped_deferral_verdict(actual,unit,list(approved.values()))
        self.assertEqual(result["deferredOmissions"],[first])
        self.assertFalse(result["deferralCoversRegression"])
        errors = complete_article_errors([], [result], {"Fixture.Model"})
        self.assertEqual(errors[0]["omissions"],[second])
        self.assertTrue(complete_article_errors([base],[result],{"Fixture.Model"}))
        only_first = dict(actual,definiteOmissions=[first],unverifiedSourceSpans=[dict(start=0,end=3)])
        result = scoped_deferral_verdict(only_first,unit,list(approved.values()))
        self.assertFalse(complete_article_errors([base],[result],{"Fixture.Model"}))
        self.assertTrue(complete_article_errors([base],[dict(result,deferralCoversRegression=False)],{"Fixture.Model"}))


if __name__ == "__main__":
    unittest.main()
