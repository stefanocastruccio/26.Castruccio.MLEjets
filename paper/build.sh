#!/bin/sh
# Build the main text, the journal supplement (S) and the complete supplement (F). Run from paper/.
set -e
python3 tools/build_supplements.py
for i in 1 2; do
  for d in main supplement_full supplement; do pdflatex -interaction=nonstopmode $d.tex > /dev/null || true; done
done
for d in main supplement_full supplement; do bibtex $d > /dev/null || true; done
for i in 1 2; do
  for d in main supplement_full supplement; do pdflatex -interaction=nonstopmode $d.tex > /dev/null || true; done
done
for d in main supplement supplement_full; do
  echo "$d: $(grep -c '^!' $d.log) errors, $(grep -ci 'undefined' $d.log) undefined, $(pdfinfo $d.pdf | grep Pages)"
done
