#!/bin/sh
set -eu
export SOURCE_DATE_EPOCH=1797336000
export FORCE_SOURCE_DATE=1
mkdir -p tmp/pdfs output/pdf
cp paper.tex tmp/main.tex
for i in 1 2; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory=tmp tmp/main.tex >tmp/tex.log || { tail -24 tmp/tex.log;exit 1; }
done
grep -Ei 'overfull|^!|output written' tmp/tex.log || true
python3 -B - <<'PY'
from pypdf import PdfReader
for i,p in enumerate(PdfReader('tmp/main.pdf').pages):
    text=p.extract_text()
    print(i+1,len(text),' '.join(text[:43].split()),'...',' '.join(text[-43:].split()))
PY
