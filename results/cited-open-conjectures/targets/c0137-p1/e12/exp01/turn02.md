```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import lcm, prod
from time import monotonic
import sympy as sp

x = sp.symbols("x")
N = 7*8191  # Seven distinct primes force phi >= 92160; t/phi(t) <= omega(t)+1.
phi = list(range(N+1))
for p in range(2, N+1):
    if phi[p] == p:
        for i in range(p, N+1, p):
            phi[i] -= phi[i]//p
groups = defaultdict(list)
for t in range(2, N+1):
    if 342 <= phi[t] < 8192:
        groups[phi[t]].append(t)

@lru_cache(None)
def cycl(t):
    return tuple(map(int, reversed(sp.cyclotomic_poly(t, x, polys=True).all_coeffs())))

@lru_cache(None)
def cofactor(ps):
    if not ps:
        return (1,)
    p = ps[-1]
    a, b = cycl(prod(ps[:-1])), cofactor(ps[:-1])
    v = [0]*(p*(len(b)-1)+len(a))
    nz = [(j, h) for j, h in enumerate(a) if h]
    for i, u in enumerate(b):
        if u:
            for j, h in nz:
                v[p*i+j] += u*h
    return tuple(v)

@lru_cache(None)
def radnorm(ps):
    # B_pr(x) = B_r(x^p) Phi_r(x); B_t(x) = B_rad(t)(x^(t/rad(t))).
    p, tail = ps[-1], ps[:-1]
    a = cycl(prod(tail))
    if len(a) <= p:
        return sum(h*h for h in a)*sum(h*h for h in cofactor(tail))
    return sum(h*h for h in cofactor(ps))

C = {t: radnorm(tuple(sorted(sp.factorint(t)))) for g in groups.values()
     if len(g) >= 2 for t in g}
for t in (427, 1254, 385, 1155, 2310, 15015):
    if t not in C:
        continue
    ps = tuple(sorted(sp.factorint(t)))
    rad = prod(ps)
    f = sp.Poly.from_list(cycl(rad)[::-1], gens=x)
    b = sp.Poly.from_list(cofactor(ps)[::-1], gens=x)
    assert b*f == sp.Poly(x**rad-1, x)
    assert C[t] == sum(int(u)**2 for u in b.all_coeffs())

S = []
npairs = 0
for D, g in sorted(groups.items()):
    for n, m in combinations(g, 2):
        npairs += 1
        L, c0 = lcm(n,m), max(C[n], C[m])
        if (L*L*c0)**12 >= 1 << D:
            S.append((D,n,m,L,c0))
print("orders, groups, max order, pairs:", sum(map(len,groups.values())), len(groups),
      max(max(g) for g in groups.values()), npairs)
print("separation rejected, survivors:", npairs-len(S), len(S))
print("survivors by D:", sorted(Counter(v[0] for v in S).items()), flush=True)

@lru_cache(None)
def at_base(t, shift):
    z = 0
    a = cycl(t)
    for u in reversed(a):
        z = (z << shift) + u
    return z, max(map(abs,a))

def centered_digits(z, shift, D):
    q = 1 << shift
    r = []
    for _ in range(D):
        u = z & (q-1)
        if u >= q//2:
            u -= q
        r.append(u)
        z = (z-u) >> shift
    return r if not z else None

def certificate(D,n,m):
    c = 2 if m == 2*n else 1
    for shift in (16, 24, 40, 64):
        a, ha = at_base(n,shift)
        b, hb = at_base(m,shift)
        u = (c*pow(a,-1,b)) % b
        if 2*u > b:
            u -= b
        v, rem = divmod(c-u*a,b)
        assert not rem
        U, V = centered_digits(u,shift,D), centered_digits(v,shift,D)
        if U is None or V is None:
            continue
        # The integer polynomial P=UA+VB-c vanishes at q=2^shift.
        # If all coefficients have magnitude <q then P=0: its first
        # nonzero coefficient would have to be a nonzero multiple of q.
        if ha*sum(map(abs,U)) + hb*sum(map(abs,V)) + c < (1 << shift):
            return sum(abs(h-j) for h,j in zip(U,V)), c, shift
    return None

start = monotonic()
left, failed = [], []
worst = None
maxnorm = None
shifts = Counter()
for i, (D,n,m,L,c0) in enumerate(S):
    if monotonic()-start > 215:
        print("budget stop at survivor index", i, flush=True)
        break
    cert = certificate(D,n,m)
    if cert is None:
        failed.append((D,n,m))
        continue
    h,c,shift = cert
    shifts[shift] += 1
    margin = D-(h**24-1).bit_length()
    row = (margin,D,n,m,h,c,L,c0)
    worst = row if worst is None else min(worst,row)
    maxnorm = max(maxnorm or (0,), (h,D,n,m))
    if h**24 >= 1 << D:
        left.append(row)
else:
    i = len(S)
print("Bezout processed, verified by digit width, reconstruction failures:", i, sorted(shifts.items()), len(failed))
print("worst (D-ceil(log2(h^24)), D,n,m,h,c,L,C):", worst)
print("largest (h,D,n,m):", maxnorm)
print("survived both:", len(left), left[:80])
print("uncertified:", failed[:40], flush=True)
```
