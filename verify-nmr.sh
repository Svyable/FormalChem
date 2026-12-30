#!/usr/bin/env bash
# Run from any directory with git, elan, and Python 3 installed.
# Pass --open-drafts to submit the checked heads using your authenticated gh CLI.
set -euo pipefail
case "${1:-}" in
  ""|--open-drafts) ;;
  *) echo "usage: bash verify-nmr.sh [--open-drafts]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git clone --no-checkout https://github.com/Svyable/FormalChem.git "$tmp/src"
cd "$tmp/src"
verify() {
  local branch=$1 TARGET=$2 MOD=$3 NAMES=$4
  test "$(git rev-parse "origin/$branch")" = "$TARGET"
  git checkout --detach "$TARGET"
  if [ ! -d .lake/packages ]; then lake exe cache get; fi
test "$(git rev-parse HEAD)" = "$TARGET"
lake build "$MOD"
printf 'import %s\n' "$MOD" > Audit.lean
for n in $NAMES; do echo "#print axioms $MOD.$n" >> Audit.lean; done
lake env lean Audit.lean | tee audit.log
python3 - "$MOD" $NAMES <<'PY'
import re, sys
log = open('audit.log').read()
for n in sys.argv[2:]:
    key = sys.argv[1]+'.'+n
    match = re.search(re.escape(key)+r"' depends on axioms: *\[([^\]]*)\]", log)
    if not match and key+"' does not depend on any axioms" in log:
        continue
    assert match, key
    assert set(match[1].replace(',', ' ').split()) <= {'propext','Classical.choice','Quot.sound'}, key
PY
  lake env leanchecker --fresh "$MOD"
  rm Audit.lean audit.log
}
verify research/nmr-inverse 2d1e6668bb905d26804df488f5ee57034c474d15 FormalChem.SpectroscopyAndPhotochemistry.SpinEchoInverse 'log_signal recover_both single_count gradient_alias'
verify research/nmr-robustness 8fbb0a404a7f6c34536aeb87971c76e89706dcd9 FormalChem.SpectroscopyAndPhotochemistry.SpinEchoRobustness 'fits_iff pair_iff compress four_necessary'
verify research/nmr-design 0e616eaee932b67cb1c3305a8e371f6aee105cdc FormalChem.SpectroscopyAndPhotochemistry.SpinEchoDesign 'error_bound attain minimax_lower extreme_counts'

if [[ ${1:-} == --open-drafts ]]; then
  submit() {
    local branch=$1 target=$2 title=$3 message=$4
    test "$(git ls-remote origin "refs/heads/$branch" | cut -f1)" = "$target"
    if [[ -n $(gh pr list -R FormalChem/FormalChem --author Svyable --head "$branch" --json number --jq '.[].number') ]]; then
      echo "Existing draft or PR for $branch"
      return
    fi
    gh pr create --draft --repo FormalChem/FormalChem --base main --head "Svyable:$branch" \
      --title "Spectroscopy: $title" --body "$message

Independent part of a three-module CPMG series under M5-W25-SpinEcho. Retain sibling imports and support paths when integrating. Assumes fixed duration and ideal pulse spacing.

AI-assisted with OpenAI Codex. Focused build, named axiom audit and fresh leanchecker replay passed locally at $target. Full CI and independent review pending."
  }
  submit research/nmr-inverse 2d1e6668bb905d26804df488f5ee57034c474d15 'two-count CPMG inversion' 'Recover diffusivity and a common amplitude. Exhibit single-count and uncalibrated-gradient ambiguities.'
  submit research/nmr-robustness 8fbb0a404a7f6c34536aeb87971c76e89706dcd9 'sharp four-reading CPMG compression' 'Eliminate a shared intercept under bounded log errors. For distinct weights, preserve the entire feasible slope interval with two pairs. Exhibit necessity of four readings.'
  submit research/nmr-design 0e616eaee932b67cb1c3305a8e371f6aee105cdc 'minimax CPMG count selection' 'Prove the endpoint bound, attainment and indistinguishable slopes for arbitrary estimators under a common log-error budget. Order count pairs by their calibrated weights.'
fi
