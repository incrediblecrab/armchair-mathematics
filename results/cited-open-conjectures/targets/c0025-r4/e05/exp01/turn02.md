```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from ctypes.util import find_library
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd
from sympy import divisors, factorint, primerange
import sys

print("Offline backends:", {x: which(x) for x in ("gap", "sage", "julia", "gap.sh")})
print("Python bindings:", {x: find_spec(x) is not None
                           for x in ("sage", "libgap", "gappy", "juliacall")})
print("Public GAP library:", find_library("gap"))
for base in {Path("/usr"), Path("/usr/local"), Path("/opt/homebrew"), Path(sys.prefix), Path("/opt")}:
    for pattern in ("share/gap/pkg/[Tt][Oo][Mm]*", "share/gap/pkg/[Cc][Tt][Bb]*",
                    "lib/gap/pkg/[Tt][Oo][Mm]*", "share/gap*/pkg/[Tt][Oo][Mm]*",
                    "sage*/local/share/gap/pkg/[Tt][Oo][Mm]*",
                    "gap*/pkg/[Tt][Oo][Mm]*", "Cellar/gap/*/lib/gap/pkg/[Tt][Oo][Mm]*"):
        for path in base.glob(pattern):
            print("Public package data:", path)
for pat in ("*tomlib*", "*.tom", "*.tom.gz", "*.tmr", "*.tmr.gz", "*ctbllib*"):
    for path in Path(".").glob(pat):
        print("Workspace data:", path)

# Reconstruct the maximal-by-cyclic marks independently for the PSL2 portion
# of the search. Without a local catalogue, keep the q-range explicit rather
# than claiming that every q in it is a TomLib entry.
LIMIT = 65536
bound = Fraction(89, 325)
phi = list(range(LIMIT + 2))
for k in range(2, len(phi)):
    if phi[k] == k:
        for i in range(k, len(phi), k):
            phi[i] -= phi[i] // k

@cache
def nontrivial_divisors(t):
    return tuple(map(int, divisors(t)[1:]))

@cache
def projective_spectrum(p, e, projective_general=False):
    q = p ** e
    z = 1 if projective_general else gcd(2, q - 1)
    n = q * (q*q - 1) // z
    counts = Counter({1: 1, p: q*q - 1})
    for t in ((q-1)//z, (q+1)//z):
        for d in nontrivial_divisors(t):
            counts[d] += (n // (2*t)) * phi[d]
    assert sum(counts.values()) == n
    return counts

def maximal_profiles(p, e):
    # Dickson's maximal subgroup list. The flag says that all local
    # order-p cyclic subgroups map into one of two ambient classes, if split.
    q = p**e
    z = gcd(2, q-1)
    s, t = (q-1)//z, (q+1)//z
    borel = {1: 1, p: q-1, **{d: q*phi[d] for d in nontrivial_divisors(s)}}
    yield "Borel", q*s, borel, False, 1
    for name, a, maximal in (("N(split)", s, p == 2 or q >= 13),
                             ("N(nonsplit)", t, p == 2 or q not in (7, 9))):
        if maximal:
            spec = Counter({1: 1, **{d: phi[d] for d in nontrivial_divisors(a)}})
            spec[2] += a
            yield name, 2*a, spec, False, 1
    for ell in factorint(e):
        f = e // int(ell)
        r = p**f
        if r == 2:
            continue  # S3 is already in a torus normalizer.
        general = ell == 2 and p != 2
        spec = projective_spectrum(p, f, general)
        name = f"{'PGL' if general else 'PSL'}2({r})"
        yield name, sum(spec.values()), spec, general, 2 if general else 1
    if p % 2:
        if e == 1 and q % 8 in (3, 5) and q % 10 not in (1, 9):
            yield "A4", 12, {1:1, 2:3, 3:8}, True, 1
        if e == 1 and q % 8 in (1, 7):
            yield "S4", 24, {1:1, 2:9, 3:8, 4:6}, True, 2
        if q % 10 in (1, 9) and (e == 1 or (e == 2 and p % 10 in (3, 7))):
            yield "A5", 60, {1:1, 2:15, 3:20, 5:24}, True, 2

def audit(p, e):
    q = p**e
    z = gcd(2, q-1)
    N = q*(q*q-1)//z
    split_p = p != 2 and e % 2 == 0
    # Each semisimple cyclic subgroup is in a unique torus of its type,
    # whose normalizer has order 2t. A cyclic unipotent subgroup is a
    # prime-field line of parameters, modulo square scalings in PSL2.
    ambient = {}
    for t in ((q-1)//z, (q+1)//z):
        for d in nontrivial_divisors(t):
            assert (d, 0) not in ambient
            ambient[d, 0] = 2*t
    ambient[1, 0] = N
    for j in range(1 + split_p):
        numerator = N*(p-1)*(1 + split_p)
        assert numerator % (q*q-1) == 0
        ambient[p, j] = numerator // (q*q-1)
    mass = {}
    for (d, j), normalizer in ambient.items():
        assert normalizer % d == 0 and N % normalizer == 0
        diag = normalizer // d
        mass[d, j] = N*phi[d] // (d*diag)
    assert sum(mass.values()) == N

    rows = []
    for name, h, spec, one_p_class, copies in maximal_profiles(p, e):
        assert sum(spec.values()) == h and N % h == 0 and h < N
        for copy in range(copies):
            local = {(d, 0): count for d, count in spec.items()}
            if split_p and p in spec:
                v = local.pop((p, 0))
                if one_p_class:
                    local[p, copy % 2] = v
                else:
                    assert v % 2 == 0
                    local[p, 0] = local[p, 1] = v//2
            assert local.keys() <= mass.keys()
            # Double-count (coset, generator) incidences in a cyclic class.
            marks = {}
            for c, w in mass.items():
                marks[c], rem = divmod((N//h)*local.get(c, 0), w)
                assert rem == 0
            assert marks[1, 0] == N//h and sum(mass[c]*marks[c] for c in mass) == N
            omitted = tuple((c, w) for c, w in sorted(mass.items()) if not marks[c])
            D = sum(w for _, w in omitted)
            rows.append((Fraction(D, N), q, name, copy+1, N//h, D, N, omitted))
    return rows

tested = actions = 0
ties, violations, nearest = [], [], []
best = None
sample = {}
for p in map(int, primerange(2, LIMIT+1)):
    q, e = p, 1
    while q <= LIMIT:
        if q >= 4:
            rr = audit(p, e)
            tested += 1
            actions += len(rr)
            if q <= 32:
                sample[q] = (len(rr), str(min(r[0] for r in rr)))
            for r in rr:
                delta = r[0]
                if delta < bound:
                    violations.append(r)
                elif delta == bound:
                    ties.append(r)
                elif best is None or delta < best:
                    best, nearest = delta, [r]
                elif delta == best:
                    nearest.append(r)
        q *= p
        e += 1
print("PSL2 indexed by prime power 4 <= q <=", LIMIT,
      ": parameters", tested, "maximal-class rows", actions)
print("q: (# maximal classes, minimum delta):", sorted(sample.items()))
print("Violations:", violations, "ties:", ties)
print("Smallest positive gap:", best-bound)
print("(delta,q,H,copy,degree,D,|G|,omitted ((order,class),mass)):", nearest)
```
