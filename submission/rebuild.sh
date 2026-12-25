#!/bin/sh
# Rebuild the generated theorem fragments, the experiment tables, the new proofs
# and the submission PDF. Run from the repository root.
set -eu
cd "$(dirname "$0")/.."

echo "== 1. Isabelle theorem statement fragments"
python3 submission/paper/gen_statements.py

echo "== 2. Experiment tables from result files"
python3 submission/paper/gen_tables.py
python3 submission/paper/gen_inventory.py

echo "== 3. New proof sessions"
isabelle build -o parallel_proofs=0 -d . -d research \
  RTG_Offline RTG_One_Tape CommonMark_Bounds

echo "== 4. Submission PDF"
submission/paper/build.sh
echo "done: build/paper-submission/main.pdf"
