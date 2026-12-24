#!/bin/sh
# Build the LIPIcs submission PDF. Usage:
#   submission/paper/build.sh            latex only (uses generated statements)
#   submission/paper/build.sh --statements   regenerate theorem fragments first
set -eu
cd "$(dirname "$0")/../.."
paper=submission/paper
out=build/paper-submission
mkdir -p "$out"

if [ "${1:-}" = "--statements" ]; then
  python3 "$paper/gen_statements.py"
fi

ISABELLE_HOME_DIR=$(isabelle getenv -b ISABELLE_HOME)
LIPICS=$(isabelle getenv -b ISABELLE_LIPICS_HOME)
TEXINPUTS="$LIPICS:$ISABELLE_HOME_DIR/lib/texinputs:$paper:${TEXINPUTS:-}"
export TEXINPUTS

# Copy inputs into the build directory so that pdflatex does not pollute the sources.
cp "$paper/main.tex" "$paper/refs.bib" "$out/"
cp -r "$paper/generated" "$paper/figures" "$paper/tables" "$out/"
cd "$out"
run() { pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null || {
  echo "pdflatex failed; see $out/main.log"; tail -25 main.log; exit 1; }; }
run
if grep -q '\\citation' main.aux; then
  bibtex main >/dev/null || { echo "bibtex failed; see $out/main.blg"; cat main.blg; exit 1; }
fi
run
run
echo "PDF: $out/main.pdf"
