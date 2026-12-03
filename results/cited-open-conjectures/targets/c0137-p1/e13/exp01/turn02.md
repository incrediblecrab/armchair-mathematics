```python
from collections import defaultdict
from hashlib import sha256
from math import comb, prod
import sympy as sp

x = sp.Symbol("x")
limit = 16384
# Seven distinct prime factors already force phi(t) >= 92160.
pr = (2, 3, 5, 7, 11, 13, 17)
assert prod(p-1 for p in pr) > limit
assert prod(pr[:6]) < 7*prod(p-1 for p in pr[:6])
N = 7*(limit-1)
phi = list(range(N+1))
primes = []
for p in range(2, N+1):
    if phi[p] == p:
        primes.append(p)
        for k in range(p, N+1, p):
            phi[k] -= phi[k]//p

groups = defaultdict(list)
for t in range(2, N+1):
    if phi[t] < limit:
        groups[phi[t]].append(t)
groups = sorted((D, ts) for D, ts in groups.items() if len(ts) >= 2)
for lo, hi in [(1,342), (342,limit)]:
    sub = [ts for D,ts in groups if lo <= D < hi]
    print("D range, repeated totients, indices, pairs, max index:",
          (lo,hi-1), len(sub), sum(map(len,sub)),
          sum(comb(len(ts),2) for ts in sub), max(map(max,sub)))

halves = [(1,-1,0,0,0,1), (1,-1,0,1,0,0), (1,0,1,-1,0,-1),
          (1,0,1,1,0,1), (1,1,0,-1,0,0), (1,1,0,0,0,-1)]

def modular_root(a):
    p = 10**9
    while True:
        p = int(sp.nextprime(p))
        f = sp.Poly.from_list(a, gens=x, modulus=p)
        for r in sorted(int(z)%p for z in f.ground_roots()):
            order = int(sp.n_order(r,p))
            if order > N:
                assert f.eval(r) == 0
                return p, r, order

def evaluations(p,r):
    v = [0]*(N+1)
    z = 1
    for t in range(1,N+1):
        z = z*r % p
        v[t] = z-1
    # In-place multiplicative Mobius inversion of r^t-1.
    for ell in primes:
        for t in range(N//ell*ell, 0, -ell):
            v[t] = v[t]*pow(v[t//ell], -1, p) % p
    for t in (1,2,6,11,45,105,385,884,1680):
        assert v[t] == int(sp.cyclotomic_poly(t,x,polys=True).eval(r)) % p
    return v

for half in halves:
    a = half + half[-2::-1]
    F = sp.Poly.from_list(a, gens=x, domain=sp.ZZ)
    p,r,order = modular_root(a)
    v = evaluations(p,r)
    collisions = []
    digest = sha256()
    for D,ts in groups:
        seen = defaultdict(list)
        for t in ts:
            w = v[t]
            for u in seen.get((-w)%p, ()):
                collisions.append((D,u,t))
            seen[w].append(t)
            digest.update(t.to_bytes(4,"big") + w.to_bytes(4,"big"))
    print("half, prime, root, order, residue-table SHA256, collisions:",
          half,p,r,order,digest.hexdigest(),collisions, flush=True)
    for D,n,m in collisions:
        S = sp.cyclotomic_poly(n,x,polys=True) + sp.cyclotomic_poly(m,x,polys=True)
        Q,R = S.div(F)
        assert Q*F + R == S
        if not R.is_zero:
            print("  rejected by exact remainder:", (n,m), R.all_coeffs())
            continue
        content, factors = S.factor_list()
        cyclo = [(g,e) for g,e in factors if g.is_cyclotomic]
        noncyclo = [(g,e) for g,e in factors if not g.is_cyclotomic]
        C = prod((g**e for g,e in cyclo), sp.Poly(1,x,domain=sp.ZZ))
        T = S.exquo(C)
        assert T == content*prod((g**e for g,e in noncyclo),sp.Poly(1,x,domain=sp.ZZ))
        print("  EXACT HIT:", (n,m), "cyclotomic factors with multiplicities:",
              [(g.all_coeffs(),e) for g,e in cyclo], "content:", content,
              "noncyclotomic factors with multiplicities:",
              [(g.all_coeffs(),e) for g,e in noncyclo],
              "Nicol counterexample:", sum(e for g,e in noncyclo) >= 2)
```
