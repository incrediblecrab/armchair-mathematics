#!/usr/bin/env bash
# Build the C programs (the lattice enumerator and the n = 16, 17 census). The binaries are git-ignored; scripts/reproduce.sh and CI call this first. $CC overrides the compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
CC="${CC:-cc}"
"$CC" -O3 -std=c99 -Wall -o src/subgroups src/subgroups.c
"$CC" -O3 -std=c99 -Wall -o src/census16 src/census16.c
echo "built: subgroups census16"
