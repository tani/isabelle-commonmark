#!/bin/sh
# Rebuild the synthetic export, measure both families, and merge steps.csv.
set -eu
python3 submission/experiments/scaling/steps_synthetic.py
python3 submission/experiments/scaling/steps_commonmark.py
python3 submission/experiments/scaling/merge_steps.py
