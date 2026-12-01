```python
from itertools import product, accumulate
from math import comb
import sympy as sp

t = sp.symbols("t")
cap = (24, 5, 5)

def nr(k, i, j):
    return 1 + (i > 0) + (j > 0) if k else min(3, min(2, i) + min(2, j))

def cyclic(k, i, j):
    # Every element must lie in a parallel pair, a line triple, or a 2A+2B circuit.
    return ((k != 1 or max(i,j) >= 2)
            and (not i or i >= 3 or (i == 2 and (k or j >= 2)))
            and (not j or j >= 3 or (j == 2 and (k or i >= 2))))

def gap_polys(p0, p1, n):
    seq = [p0, p1]
    while len(seq) <= n:
        p, q = seq[-1], [0] + seq[-2]
        seq.append([-(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0)
                    for i in range(max(len(p),len(q)))])
    return seq

# In the flag f-vector chain formula a hit is b and a skipped rank is a-b.
# In states "previous letter not a / a", the skipped-rank matrix is
# D=[[-1,t],[-1,0]]. The empty-chain factor is (D^h)[0,0];
# the factor before a hit b is the sum of row zero of D^h.
empty = gap_polys([1], [-1], sum(cap))
hit = gap_polys([1], [-1,1], sum(cap))
Cbin = [[comb(i,j) for j in range(i+1)] for i in range(max(cap)+1)]

# C is the complement of a flat: its upper interval has rank nullity(C).
data = {}
for v in product(*(range(n+1) for n in cap)):
    k,i,j = v
    rn = nr(*v)
    nocoloop = all(nr(*(v[h] - (h == z) for h in range(3))) == rn
                   for z in range(3) if v[z])
    assert bool(cyclic(*v)) == nocoloop
    if not nocoloop:
        continue
    r = sum(v) - rn
    if r == 0:
        assert sum(v) == 0
        data[v] = (0, [1], [1])
        continue
    diff = [0]*(r+2)
    agg = {}
    for u in product(*(range(n+1) for n in v)):
        if u not in data:
            continue
        l, hsub, gsub = data[u]
        d = r-l
        z = Cbin[k][u[0]]*Cbin[i][u[1]]*Cbin[j][u[2]]
        # (F*)^{-1} H* = (zeta^rev)^sgn, from Propositions 4.6-4.7.
        w = (-1 if d%2 == 0 else 1)*z
        for s,c in enumerate(hsub):
            diff[s] += w*c
            diff[s+d+1] -= w*c
        if l:
            if l not in agg:
                agg[l] = [0]*len(gsub)
            for s,c in enumerate(gsub):
                agg[l][s] += z*c
    H = list(accumulate(diff))[:r+1]
    H[r] += (-1)**r
    assert H.pop() == 0 and H == H[::-1]
    G = [0]*((r-1)//2+1)
    for s,c in enumerate(empty[r-1]):
        if c:
            G[s] += c
    for l,P in agg.items():
        for h,c in enumerate(hit[r-l-1]):
            if c:
                for s,w in enumerate(P):
                    G[h+s] += c*w
    reconstructed = [0]*r
    for s,c in enumerate(G):
        for h in range(r-2*s):
            reconstructed[h+s] += c*comb(r-1-2*s,h)
    assert reconstructed == H
    data[v] = r,H,G

shapes = [(3,3),(3,5),(5,5)]
roots = {}
for a,b in shapes:
    for m in range(4,25):
        r,H,G = data[m,a,b]
        P = sp.Poly.from_list(G[::-1], t, domain="ZZ")
        isol = P.intervals(eps=sp.Rational(1,2**55), fast=True)
        assert len(isol) == (r-1)//2 and all(e == 1 and hi < 0 for (lo,hi),e in isol)
        roots[m,a,b] = [(-hi,-lo) for (lo,hi),e in reversed(isol)]
    passed = []
    for m in range(4,24):
        old,new = roots[m,a,b],roots[m+1,a,b]
        chain = [v for pair in zip(new,old) for v in pair] + new[len(old):]
        if all(v[1] < w[0] for v,w in zip(chain,chain[1:])):
            passed.append(m)
    print("strict consecutive interlacings", (a,b), len(passed), "/20; exceptions",
          sorted(set(range(4,24))-set(passed)), flush=True)

def signed_eval(G,q):
    p, den = int(q.p), int(q.q)
    val,power = G[-1],1
    for c in G[-2::-1]:
        power *= den
        val = c*power-p*val
    return (val > 0)-(val < 0)

def mesh(parts):
    return [sp.Rational(parts+i,parts)*sp.Rational(2)**e
            for e in range(-48,10) for i in range(parts)]

for a,b in shapes:
    gs = [data[m,a,b][2] for m in range(4,25,4)]
    last = 1
    shared = []
    for q in mesh(32):
        signs = {signed_eval(g,q) for g in gs}
        if signs == {-last}:
            shared.append(str(q))
            last = -last
    print("shared alternating evaluations of all six G(-q), from q=0", (a,b), shared)

# At fixed ground-set size, seek cuts separating every gamma root
# simultaneously for all available line sizes and shared multiplicities.
available = sorted(set(sum(v) for v in roots))
grid = mesh(16)
for n in available:
    keys = [v for v in roots if sum(v)==n]
    if len(keys) < 2:
        continue
    d = len(roots[keys[0]])
    cuts = []
    for s in range(d-1):
        lo = max(roots[v][s][1] for v in keys)
        hi = min(roots[v][s+1][0] for v in keys)
        options = [q for q in grid if lo < q < hi]
        if options:
            cuts.append(min(options, key=lambda q:(max(int(q.p),int(q.q)),int(q.p))))
    if len(cuts) != d-1:
        print("not fully separated on grid at n",n,len(cuts),"/",d-1)
    else:
        assert all([signed_eval(data[v][2], q) for q in cuts] ==
                   [(-1)**j for j in range(1,d)] for v in keys)
        print("common cuts at n",n,"across",len(keys),"shapes: full",
              [str(q) for q in cuts] if n in (14,30) else "")
```
