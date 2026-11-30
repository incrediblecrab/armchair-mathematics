#!/usr/bin/env bash
# Build the independent C brute forces and the quadratic-residue generator that src/final_check.py calls. The binaries are git-ignored; scripts/reproduce.sh and CI call this first. $CC overrides the compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
CC="${CC:-cc}"
"$CC" -O3 -o src/verify_zp   src/verify_zp.c -lm
"$CC" -O3 -pthread -o src/verify_zpx src/verify_zpx.c -lm
"$CC" -O3 -o src/verify_n    src/verify_n.c -lm
"$CC" -O3 -o src/verify_two  src/verify_two.c -lm
"$CC" -O3 -o src/verify_zm   src/verify_zm.c -lm
"$CC" -O3 -o src/verify_base src/verify_base.c -lm
"$CC" -O3 -o src/rabung      src/rabung.c -lm
"$CC" -O3 -o src/search      src/search.c -lm
echo "built: verify_zp verify_zpx verify_n verify_two verify_zm verify_base rabung search"
