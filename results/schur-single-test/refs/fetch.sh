#!/bin/sh
# Re-download the sources behind this folder into refs/. Nothing fetched here is committed: the folder's .gitignore excludes everything in refs/ except this script and README.md.
# The gate (src/final_check.py) needs none of these files. drat-trim is needed only by src/regenerate.py, which rebuilds the LRAT certificates from scratch.
set -e
cd "$(dirname "$0")"

# drat-trim by Marijn Heule and Nathan Wetzler (MIT licence), pinned to the commit whose drat-trim.c produced the committed LRAT certificates.
C=2e3b2dc0ecf938addbd779d42877b6ed69d9a985
curl -sSfL "https://raw.githubusercontent.com/marijnheule/drat-trim/$C/drat-trim.c" -o drat-trim.c
curl -sSfL "https://raw.githubusercontent.com/marijnheule/drat-trim/$C/LICENSE" -o drat-trim-LICENSE
shasum -a 256 -c <<'EOF'
d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee  drat-trim.c
EOF

# Tanbir Ahmed, Luis Boza, M. Pastora Revuelta, arXiv:2612.27463v1 (December 16, 2026). The question is in Section 8 (page 23), the definitions on page 3, Theorem 1.1 on page 2. A different hash means arXiv has rebuilt the PDF; the text should still be v1.
curl -sSfL "https://arxiv.org/pdf/2612.27463v1" -o 2612.27463v1.pdf
shasum -a 256 -c <<'EOF' || echo "note: 2612.27463v1.pdf differs from the copy read on December 19, 2026"
ae77d2a521885349ed73dd3fd5ae1231589187077021ad5f199783285553e2ee  2612.27463v1.pdf
EOF

echo "fetched into $(pwd)"
