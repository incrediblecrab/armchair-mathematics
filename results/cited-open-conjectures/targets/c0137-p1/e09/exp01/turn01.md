```python
from collections import Counter, defaultdict
from itertools import combinations, product
from time import monotonic
from ctypes.util import find_library
from shutil import which
import sympy as sp

start = monotonic()
try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

print("Backends:", {"python-flint": fmpz_poly is not None,
      "libflint": find_library("flint"), "libpari": find_library("pari"),
      "gp": which("gp"), "sage": which("sage")}, flush=True)

# Generate by prime powers, in increasing prime order. Every prime p
# dividing an eligible index satisfies p-1 <= phi(n) <= 341.
B = 341
primes = list(sp.primerange(2, B + 2))
groups = defaultdict(list)

def generate(n, d, first):
    if n > 1:
        groups[d].append(n)
    for i in range(first, len(primes)):
        p = primes[i]
        q, t = p, p - 1
        if d*t > B:
            break
        while d*t <= B:
            generate(n*q, d*t, i+1)
            q *= p
            t *= p

generate(1, 1, 0)
for ns in groups.values():
    ns.sort()
pairs = [(d,n,m) for d,ns in sorted(groups.items()) for n,m in combinations(ns,2)]
indices = sorted(n for ns in groups.values() for n in ns)
assert len(indices) == len(set(indices))
print("Indices, max index, groups, nonsingleton groups, pairs, odd doublings, pairs beyond index 500:",
      len(indices), max(indices), len(groups), sum(len(ns)>1 for ns in groups.values()),
      len(pairs), sum(m==2*n and n%2==1 for d,n,m in pairs),
      sum(m>500 for d,n,m in pairs), flush=True)

x = sp.Symbol("x")
def cyclo(n):
    if fmpz_poly is not None:
        return fmpz_poly.cyclotomic(n)
    return sp.cyclotomic_poly(n, x, polys=True)
def coeffs(f):
    return tuple(map(int, list(f) if fmpz_poly is not None else reversed(f.all_coeffs())))

P = {n: cyclo(n) for n in [1]+indices}
C = {coeffs(f): n for n,f in P.items()}
assert len(C) == len(P)

# Independent exact quartic screen. The root annulus bounds |a| and |c|
# by 4R (apply it also to inverse roots), and |b| by 6R^2.
T = 257
def evaluate(cs):
    v = 0
    for z in reversed(cs):
        v = v*T + z
    return v
V = {n:evaluate(coeffs(P[n])) for n in indices}
grid = hits = 0
for a,b,c in product(range(-5,6), range(-11,12), range(-5,6)):
    if a == c:
        continue  # reciprocal quartics are handled by the trace argument
    grid += 1
    modulus = evaluate((1,c,b,a,1))
    for d,ns in groups.items():
        if d < 4 or len(ns)<2:
            continue
        seen = defaultdict(list)
        for m in ns:
            r = V[m] % modulus
            for n in seen.get((-r) % modulus, ()):
                hits += 1
                F = (fmpz_poly([1,c,b,a,1]) if fmpz_poly is not None
                     else sp.Poly(x**4+a*x**3+b*x**2+c*x+1,x))
                S = P[n]+P[m]
                rem = S % F if fmpz_poly is not None else S.rem(F)
                print("Quartic evaluation hit:", n,m,(a,b,c),"exact remainder:",rem, flush=True)
            seen[r].append(m)
print("Nonreciprocal quartics screened, evaluation hits:", grid,hits, flush=True)

stats = Counter()
for j,(d,n,m) in enumerate(pairs):
    if monotonic()-start > 235 or (fmpz_poly is None and d>40):
        break
    S = P[n]+P[m]
    scalar, fac = S.factor() if fmpz_poly is not None else S.factor_list()
    scalar = int(scalar)
    rebuilt = scalar
    cyc, non = [], []
    for g,e in fac:
        e = int(e)
        rebuilt *= g**e
        cs = coeffs(g)
        if cs in C:
            cyc.append((C[cs],e))
        else:
            non.append((cs,e))
    assert rebuilt == S
    k = sum(e for cs,e in non)
    stats["pairs"] += 1
    stats["stripped_at_least_one"] += bool(cyc)
    stats["repeated_cyclotomic"] += any(e>1 for _,e in cyc)
    stats["scalar_2_only" if k==0 else "one_noncyclotomic" if k==1 else "split"] += 1
    if not k:
        assert scalar == 2
    if k>1 or any(len(cs)==5 and cs[0]==cs[-1]==1 for cs,e in non):
        print("EXCEPTION:", (n,m), "scalar:", scalar, "cyclotomic orders/exponents:", cyc,
              "noncyclotomic ascending coefficients/exponents:", non, flush=True)
        for cs,e in non:
            possible = ([1] if len(cs)==2 else []) + groups.get(len(cs)-1,[])
            print("Noncyclotomic certificate (order, differing coefficient index):",
                  [(i,next(h for h,(v,w) in enumerate(zip(cs,coeffs(P[i]))) if v!=w))
                   for i in possible], flush=True)
print("Factorization counts:", dict(stats), "of", len(pairs),
      "next pair:", pairs[stats["pairs"]] if stats["pairs"]<len(pairs) else None,
      "seconds:", round(monotonic()-start,2), flush=True)
```
