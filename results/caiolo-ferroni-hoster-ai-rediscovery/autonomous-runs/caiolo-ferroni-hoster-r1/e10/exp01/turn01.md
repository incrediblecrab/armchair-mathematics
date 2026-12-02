```python
from collections import Counter, defaultdict
from functools import cache
from math import comb, floor
from fractions import Fraction
import numpy as np

R = 20
B = 1 << 144
geom = [(B**(d+1)-1)//(B-1) for d in range(R+1)]

@cache
def parts(n, cap):
    if n == 0:
        return [()]
    return [(a,)+p for a in range(min(n, cap), 0, -1)
            for p in parts(n-a, a)]

@cache
def steps(p):
    # First time slot: either place a singleton's saturation or choose
    # any subset of a nonsingleton's remaining, distinguishable leaves.
    if not p:
        return {(): 1}
    a, tail = p[0], p[1:]
    out = defaultdict(int)
    for q, w in steps(tail).items():
        if a == 1:
            out[q] += w
        for b in range(1, a+1):
            u = tuple(sorted((b,)+q, reverse=True))
            out[u] += w*comb(a-1, b-1)
    return dict(out)

@cache
def flag(p, jumps):
    if not jumps:
        return int(not p)
    rem = sum(p)-jumps[0]
    return sum(w*flag(q, jumps[1:]) for q,w in steps(p).items()
               if sum(q) == rem)

@cache
def packed(p):
    if not p:
        return 1
    n = sum(p)
    byjump = [0]*(n+1)
    for q,w in steps(p).items():
        if q != p:
            byjump[n-sum(q)] += w*packed(q)
    # A H* = Z(-x), as in Props. 4.6-4.7.  The RHS is the
    # one-slot flag, so only a forest with no leaves contributes.
    return ((-B)**n if p[0] == 1 else 0) - sum(
        (-1)**d * geom[d] * byjump[d] for d in range(1,n+1))

def unpack(v, n):
    h = []
    for _ in range(n):
        v,c = divmod(v,B)
        h.append(c)
    assert v == 0 and h == h[::-1]
    return h

def gamma(h):
    s = len(h)-1
    g = []
    for j in range(s//2+1):
        g.append(h[j]-sum(g[i]*comb(s-2*i,j-i) for i in range(j)))
    assert all(c > 0 for c in g), (h,g)
    assert h == [sum(g[i]*comb(s-2*i,k-i) for i in range(len(g))
                     if i <= k <= s-i) for k in range(s+1)]
    return tuple(g)

# Direct enumeration, using rank = sum_C min(|vertices C|, |edges C|).
n = 5
edges = [(i,i) for i in range(n)] + [(0,1),(0,1),(1,2),(2,0),(2,3),(3,4),(3,4)]
def components(mask):
    parent = list(range(n))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    selected = [e for i,e in enumerate(edges) if mask >> i & 1]
    for i,j in selected:
        parent[root(i)] = root(j)
    vs = Counter(root(i) for i in range(n))
    es = Counter(root(i) for i,j in selected)
    return vs, es

N = 1 << len(edges)
rk = []
for m in range(N):
    vs,es = components(m)
    rk.append(sum(min(c,es[k]) for k,c in vs.items()))
flats = sorted((m for m in range(N) if all(
    rk[m | (1<<i)] > rk[m] for i in range(len(edges)) if not (m>>i & 1))),
    key=lambda m: (rk[m],m))
below = {m:[v for v in flats if v != m and v&m == v] for m in flats}
fs = Counter()
for u in range(1 << (len(edges)-n)):
    vs,es = components(u<<n)
    if all(es[k] == c-1 for k,c in vs.items()):
        fs[tuple(sorted(vs.values(), reverse=True))] += 1
full = N-1
for mask in range(1 << (n-1)):
    cuts = [0]+[j for j in range(1,n) if mask>>(j-1)&1]+[n]
    counts = {0:1}
    for j in cuts[1:]:
        counts = {m:sum(counts.get(v,0) for v in below[m])
                  for m in flats if rk[m] == j}
    jumps = tuple(b-a for a,b in zip(cuts,cuts[1:]))
    assert counts[full] == sum(w*flag(p,jumps) for p,w in fs.items())

# Independent dual-kernel inversion on the actual flats (Defs. 2.4, 2.8, 3.1).
P = {}
for a in reversed(flats):
    mu = {a:1}
    if a == full:
        P[a] = 1
        continue
    P[a] = 0
    for b in flats:
        if a == b or a&b != a:
            continue
        mu[b] = -sum(mu.get(c,0) for c in below[b])
        rev = mu[b]*B**(rk[b]-rk[a]) + sum(
            mu[c]*B**(rk[c]-rk[a]) for c in below[b] if c in mu)
        red, rem = divmod((-1)**(rk[b]-rk[a])*rev, B-1)
        assert not rem
        P[a] += red*P[b]
assert P[0] == sum(w*packed(p) for p,w in fs.items())
print("flat check:",len(flats),"flats;",sum(fs.values()),"labelled forests;",
      "all 16 flag entries agree; H* ascending",unpack(P[0],n),flush=True)

def at_negative(g,z):
    a,b = z.numerator,z.denominator
    return sum(c*(-a)**j*b**(len(g)-1-j) for j,c in enumerate(g))

for n in range(9,R+1):
    G = {p:gamma(unpack(packed(p),n)) for p in parts(n,n)}
    d = (n-1)//2
    roots = {p:np.roots([float(v) for v in g[::-1]]) for p,g in G.items()}
    suspects = [p for p,rs in roots.items() if any(
        abs(z.imag) > 1e-8 or z.real >= 0 for z in rs)]
    if suspects:
        print("requires exact isolation:",n,suspects[:4],
              [G[p] for p in suspects[:4]],flush=True)
        break
    mags = np.asarray([sorted(-z.real for z in rs) for rs in roots.values()])
    cuts = []
    for j in range(d-1):
        lo,hi = mags[:,j].max(),mags[:,j+1].min()
        if lo >= hi:
            ps = list(G)
            p,q = ps[mags[:,j].argmax()],ps[mags[:,j+1].argmin()]
            print("possible incompatible pair:",n,j,p,G[p],q,G[q],flush=True)
            break
        for k in range(150):
            den = 1<<k
            a = floor(lo*den)+1
            if a/den < hi:
                z = Fraction(a,den)
                if all((-1)**(j+1)*at_negative(g,z)>0 for g in G.values()):
                    cuts.append(z)
                    break
        else:
            raise ArithmeticError((n,j))
    print("rank",n,"partitions",len(G),"certified separators |t|",
          [str(z) for z in cuts],flush=True)
    if n == 9:
        print("rank 9 examples",[(p,G[p]) for p in [(9,),(4,3,2),(1,)*9]],flush=True)
    if len(cuts) != d-1:
        break
```
