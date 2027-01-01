#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
mkdir -p .build
export TMPDIR="$PWD/.build" TEMP="$PWD/.build" TMP="$PWD/.build"
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1
for run in 1 2 3; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory=.build paper/main.tex >.build/typeset.txt || { tail -25 .build/typeset.txt; exit 1; }
done
grep -E 'Warning|Overfull' .build/main.log && exit 1
cp .build/main.pdf paper.pdf
