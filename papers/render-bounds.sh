#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p build papers/figures
for theme in light dark; do
  options=''
  if [ "$theme" = dark ]; then options='\def\darkmode{}'; fi
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory=build -jobname="bounds-$theme" "$options\input{papers/bounds.tex}"
  page=1
  for name in separation orbit; do
    pdftocairo -svg -f "$page" -l "$page" "build/bounds-$theme.pdf" "papers/figures/$name-$theme.svg"
    page=$((page + 1))
  done
done
