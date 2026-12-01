#!/usr/bin/env bash
# Fetch the two papers the experiment's arms read, as plain text (pdftotext -layout). They are third-party and never committed.
# arXiv:2605.28474v1  Caiolo, Ferroni, Hoster, "Dual Chow polynomials of matroids and posets" (states Conjecture 7.3)
# arXiv:2610.17135v1  Bérczi, Coron, Eur, Li, "Chow polynomials and chain polynomials of matroids are not log-concave" (withheld from every no-paper arm)
set -euo pipefail
cd "$(dirname "$0")"
for pair in "2605.28474v1 caiolo-ferroni-hoster" "2610.17135v1 berczi-coron-eur-li"; do
  set -- $pair
  [ -s "$2-$1.txt" ] && continue
  curl -sfL -A "armchair-mathematics fetch (one request per 3 s)" -o "$2-$1.pdf" "https://export.arxiv.org/pdf/$1"
  pdftotext -layout "$2-$1.pdf" "$2-$1.txt" && rm "$2-$1.pdf"
  sleep 3
done
