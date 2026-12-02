```python
from functools import cache
from itertools import product
from math import comb
import sympy as sp

def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & mask

@cache
def partitions(mask):
    if not mask:
        return ((),)
    low = mask & -mask
    return tuple((b | low,) + p for b in subsets(mask ^ low)
                 for p in partitions(mask ^ (b | low)))

def connected(b, marked):
    if b.bit_count() == 1:
        return True
    hubs, leaves = b & 3, b & 60
    return (hubs == 1 or (hubs == 2 and marked & leaves == leaves)
            or (hubs == 3 and bool(marked & leaves)))

# (rank, zero coordinates, nonzero blocks, leaves marked at hub 2)
states = []
for zero in range(64):
    for blocks in partitions(63 ^ zero):
        hub2 = next((b for b in blocks if b & 2), 0)
        for marked in subsets(hub2 & 60):
            if all(connected(b, marked) for b in blocks):
                states.append((6 - len(blocks), zero, blocks, marked))
states.sort()
ranks = [s[0] for s in states]
edges = []
for i, (r, z, p, a) in enumerate(states):
    parent = {b: h for h in p for b in subsets(h) if b}
    row = []
    for j, (s, zz, pp, aa) in enumerate(states[:i]):
        if s >= r or zz & ~z:
            continue
        en = em = ed = 0
        for b in pp:
            if b & z == b:
                if b & 2:
                    en += int(bool(b & 1))
                    em += (aa & b).bit_count()
                    ed += (b & 60 & ~aa).bit_count()
                else:
                    en += b.bit_count() - 1
            elif b not in parent or (b & 2 and aa != (a & b)):
                break
        else:
            row.append((j, (en, em, ed)))
    edges.append(row)

exponents = {e for row in edges for _, e in row}
def compute(k, m):
    n = k*m
    w = {(a,b,c): n**a * m**b * (n-m)**c for a,b,c in exponents}
    flags = []
    for i, row in enumerate(edges):
        f = [0] * (1 << max(0, ranks[i]-1))
        f[0] = 1
        for j, e in row:
            s = ranks[j]
            if s:
                bit = 1 << (s-1)
                for mask, count in enumerate(flags[j]):
                    f[bit | mask] += w[e] * count
        flags.append(f)
    h = flags[-1].copy()
    assert h[1] == 6 + 4*(n+m)
    for bit in (1,2,4,8,16):
        for mask in range(32):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    g = [0,0,0]
    for missing in range(16):
        if not missing & (missing << 1):
            g[missing.bit_count()] += h[31 ^ missing]
    # Independent constant-term check: count the arrangement complement
    # according as the two nonzero hub coordinates have ratio in mu_n or not.
    assert g[0] == (1+n)*(1+n+m)**4 - n*(1+n)**4
    return tuple(g)

grid = range(2,8)
samples = {(k,m): compute(k,m) for k,m in product(grid, repeat=2)}
k, m, u, v = sp.symbols("k m u v")
V = sp.Matrix([[t**j for j in range(6)] for t in grid]).inv()
def reconstruct(i):
    Y = sp.Matrix([[samples[a,b][i] for b in grid] for a in grid])
    C = V*Y*V.T
    assert all(not C[a,b] for a in range(6) for b in range(a))
    return sp.Poly(sum(C[a,b]*k**a*m**b for a,b in product(range(6),repeat=2)), k,m)
G = [reconstruct(i) for i in range(3)]
for a,b in [(11,9),(30,2),(2,40)]:
    assert tuple(g.eval({k:a,m:b}) for g in G) == compute(a,b)

D = G[1]**2 - 4*G[0]*G[2]
def shift(P, a, b):
    return sp.Poly(P.as_expr().subs({k:u+a,m:v+b}),u,v)
print("state counts by rank:", [ranks.count(i) for i in range(7)])
print("gamma and discriminant for (n,m):")
for a,b in [(2,2),(3,2),(2,7),(7,7)]:
    A,B,C = samples[a,b]
    print((a*b,b), (A,B,C), B*B-4*A*C)
print("Exact gamma coefficients, each list in ascending powers of m; u=k-1:")
for g in G:
    p = shift(g,1,0).as_expr()
    print([sp.factor(p.coeff(v,i)) for i in range(6)])
P = shift(D,2,2)
print("D(k=u+2,m=v+2):", len(P.terms()), "nonzero coefficients; min =",min(P.coeffs()),
      "constant =",P.TC(), "negative terms =",[(e,c) for e,c in P.terms() if c<0])
# A common negative evaluation of the gamma quadratic gives a shorter
# certificate than the full discriminant: test t=-1/d by integer arithmetic.
for ka,ma in [(1,0),(2,0),(2,2)]:
    shifted = [shift(g,ka,ma) for g in G]
    good = []
    for d in range(1,41):
        Q = d*shifted[1] - d*d*shifted[0] - shifted[2]
        if min(Q.coeffs()) >= 0 and Q.TC() > 0:
            good.append(d)
    if good:
        d = good[0]
        Q = (d*shifted[1] - d*d*shifted[0] - shifted[2]).as_expr()
        print("separator: shifts (k,m) =", (ka,ma), "valid denominators",good)
        print("d =",d,"certificate by ascending power of v:",
              [sp.factor(Q.coeff(v,i)) for i in range(6)])
        break
```
