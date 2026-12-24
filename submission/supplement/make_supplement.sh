#!/bin/sh
# Build an anonymised supplementary archive of the formalization and experiments.
# Output: build/supplement/supplement.tar.gz
set -eu
cd "$(dirname "$0")/../.."
stage=build/supplement/supplement
rm -rf "$stage"
mkdir -p "$stage"

# Sources needed to check the proofs with Isabelle2025-2 and to reproduce the experiments.
cp ROOT ROOTS Makefile LICENSE NOTICE "$stage/"
cp -r theories research licenses cli test generated tools "$stage/"
mkdir -p "$stage/submission/experiments"
cp -r submission/experiments/conformance submission/experiments/scaling \
      submission/experiments/reference.sh submission/experiments/package.json \
      submission/experiments/package-lock.json "$stage/submission/experiments/" 2>/dev/null || true
# Remove build artefacts and caches from copied trees.
find "$stage" \( -name '__pycache__' -o -name '.scala-build' -o -name '.bsp' -o -name '*.pyc' \) \
  -prune -exec rm -rf {} + 2>/dev/null || true
# Scratch theories written during development are not part of the formalization.
rm -f "$stage"/research/commonmark/Scratch.thy "$stage"/research/commonmark/Explore.thy \
      "$stage"/research/commonmark/Tiny.thy "$stage"/research/commonmark/Test.thy
# Remove author-identifying text from files that must stay (notice, scripts).
sed -i -e 's|https://github.com/tani/isabelle-commonmark|[omitted for review]|g' \
       -e 's|https://github.com/tani/lean-commonmark|[omitted for review]|g' \
       -e 's|github.com/tani/isabelle-typst|[omitted for review]|g' \
       "$stage/NOTICE" "$stage/tools/setup-typst.sh" 2>/dev/null || true
# The Typst setup helper is irrelevant to checking the Isabelle theories.
rm -f "$stage/tools/setup-typst.sh"
# Result files record local paths; replace user/home/owner fragments in text files.
grep -rIl -E '/home/[^/" ]+|github\.com/tani' "$stage" 2>/dev/null | while IFS= read -r f; do
  sed -i -E 's|/home/[A-Za-z0-9_.-]+|<home>|g; s|github\.com/tani|<owner>|g' "$f"
done

# Anonymity scan.
hits=$(grep -rI -i -E 'taniguchi|masaya|github\.com/tani|tani/' "$stage" 2>/dev/null | head -20 || true)
if [ -n "$hits" ]; then
  echo "anonymity scan FAILED:" >&2
  echo "$hits" >&2
  exit 1
fi

cat > "$stage/README" <<'EOF'
Anonymised supplementary material for the submission
"Repetition Depth Is the Time Exponent" (ITP 2027).

Requirements: Isabelle2025-2 (with its bundled Java 21 and Scala 3.3.4) and Python 3.

Check the new theorems of the submission (from this directory):
  isabelle build -o parallel_proofs=0 -d . -d research \
    RTG_Offline RTG_One_Tape CommonMark_Depth

Check the full development (theories and research sessions):
  isabelle build -o parallel_proofs=0 -d . -d research

Check the supplied 652-example corpus and rebuild the standalone converter:
  make test

Reproduce the differential tests against the pinned reference implementations
(cmark 0.31.2 and commonmark.js 0.31.2; requires network access):
  submission/experiments/reference.sh
  python3 submission/experiments/conformance/run.py
Step counts and timings:
  python3 submission/experiments/scaling/steps_synthetic.py
  python3 submission/experiments/scaling/steps_commonmark.py
  python3 submission/experiments/scaling/timing.py

The manuscript itself is not included. Comments in the sources are in English; proof
scripts are Isabelle/Isar.
EOF

tar -C build/supplement --sort=name --mtime="UTC 2026-12-25" \
    --owner=0 --group=0 --numeric-owner -czf build/supplement/supplement.tar.gz \
    supplement
ls -l build/supplement/supplement.tar.gz
sha256sum build/supplement/supplement.tar.gz
