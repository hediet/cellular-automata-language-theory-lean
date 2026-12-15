#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p ../build
export SOURCE_DATE_EPOCH=1704067200 FORCE_SOURCE_DATE=1
if [ "$#" -eq 0 ]; then
  set -- traces advice fractional uniform reversal complete qbf space
fi
for paper do
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
      -output-directory=../build "$paper.tex" > "../build/$paper.outlog" || {
      tail -30 "../build/$paper.outlog"
      exit 1
    }
  done
  if grep -E 'undefined references|undefined citations|multiply defined|Rerun to get|Overfull|LaTeX Warning:' "../build/$paper.log"; then
    echo "Check $paper.tex" >&2
    exit 1
  fi
  cp "../build/$paper.pdf" .
  echo "$paper.pdf"
done
