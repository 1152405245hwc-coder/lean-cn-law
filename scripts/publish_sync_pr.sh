#!/usr/bin/env bash
# Called after the generator's allowlist check, with only generated files staged.
set -euo pipefail
branch=${1:-}
case "$branch" in
  bot/sync-status)
    title="chore(sync): refresh public progress ledger and generated registries"
    body="Generated progress, legal mappings, registries, audit and Phase-3 pages." ;;
  bot/sync-contributors)
    title="chore(contributors): sync equal contributor wall"
    body="Generated contributor data and bilingual README tables, including reviews, comments and discussions." ;;
  *) echo "Unexpected sync branch" >&2; exit 1 ;;
esac
: "${GH_TOKEN:?Missing installation token}" "${APP_SLUG:?Missing GitHub App slug}"
repo=${GITHUB_REPOSITORY:?}
login="$APP_SLUG[bot]"
ref="refs/heads/$branch"

# Never take over a draft, another author's PR or a same-named fork.
pr=$(gh api "repos/$repo/pulls?state=open&base=main&head=${repo%/*}:$branch" \
  --jq '.[] | [.number, .user.login, .head.repo.full_name, .draft] | @tsv')
if [[ -n "$pr" ]]; then
  IFS=$'\t' read -r number author source draft <<< "$pr"
  if [[ "$author" != "$login" || "$source" != "$repo" || "$draft" != false ]]; then
    echo "::error::Unexpected owner, repository or draft on PR #$number"
    exit 1
  fi
fi

git config --local credential.helper '!gh auth git-credential'
git config user.name "$login"
git config user.email "$(gh api "users/$login" --jq .id)+$login@users.noreply.github.com"
git commit -m "$title"
sha=$(git rev-parse HEAD)
remote=$(git ls-remote --refs origin "$ref")
old=${remote%%[[:space:]]*}
if [[ -n "$old" ]]; then
  git fetch --quiet --no-tags --depth=2 origin "$ref"
  [[ $(git rev-parse FETCH_HEAD) == "$old" ]] || exit 1
  # A repeated event must not reset running checks for an identical snapshot.
  if [[ $(git show -s --format='%T %P %s' "$old") == "$(git show -s --format='%T %P %s' HEAD)" ]]; then
    sha=$old
  fi
fi
if [[ "$sha" != "$old" ]]; then
  git push --force-with-lease="$ref:$old" origin "HEAD:$ref"
fi
if [[ -z "$pr" ]]; then
  number=$(gh api --method POST "repos/$repo/pulls" -f head="$branch" -f base=main \
    -f title="$title" -f body="$body" --jq .number)
fi
printf 'Generated PR #%s at `%s`\n' "$number" "$sha" >> "$GITHUB_STEP_SUMMARY"
if [[ $(gh api "repos/$repo/pulls/$number" --jq '.auto_merge != null') != true ]]; then
  gh pr merge "$number" --repo "$repo" --auto --squash --match-head-commit "$sha"
fi
