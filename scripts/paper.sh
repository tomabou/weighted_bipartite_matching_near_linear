#!/usr/bin/env bash
# Keep TeX intermediates in a directory ignored by Git.
set -euo pipefail
cd "$(dirname "$0")/../paper"
mkdir -p build
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -file-line-error \
    -output-directory=build main.tex > "build/pass-$pass.txt" || {
    tail -n 50 "build/pass-$pass.txt" >&2
    exit 1
  }
done
if grep -E 'undefined references|undefined citations|multiply defined|Overfull|Rerun to get|Missing character:' build/main.log; then
  echo 'Check paper/build/main.log.' >&2
  exit 1
fi
printf 'Built paper/build/main.pdf\n'
