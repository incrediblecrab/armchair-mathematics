```python
from itertools import product
from math import comb, factorial, lcm
from fractions import Fraction
from time import monotonic
import numpy as np

base = (23,20,19,15,14,13,9,8,7,3,2,1)
inner = (14,13,12,11,10,9,8)
rows = (1,3,6,9)
params = list(product(range(3), range(4), range(4), range(4)))

def outer(p):
    a = list(base)
    for i, d in zip(rows, p):
        a[i] += d
    return tuple(a)

upper = outer((2,3,3,3))
ends = [outer(p) for p in params]
def mask(a):
    return sum(1 << (x-1) for x in a if x)

def ideal_masks(mu):
    a = np.array([0], dtype=np.int32)
    for lo, hi in reversed(list(zip(mu, upper))):
        blocks = [] if lo else [a[:1]]
        for x in range(max(1,lo), hi+1):
            b = 1 << (x-1)
            blocks.append(a[:a.searchsorted(b)] + b)
        a = np.concatenate(blocks)
    return a

pop = np.array([x.bit_count() for x in range(4096)], dtype=np.int16)
wt = np.array([sum(j+1 for j in range(12) if x >> j & 1)
               for x in range(4096)], dtype=np.int16)
D = lcm(*range(1,76))
F = factorial(75)
fall = [1]
weights = [[] for _ in range(76)]
for k in range(1,76):
    fall = [a-(k-1)*b for a,b in zip([0]+fall,fall+[0])]
    for j in range(1,k+1):
        weights[j].append(fall[j]*(F//factorial(k)))

def sweep(s):
    mu = tuple(x-int(i >= 7-s) for i,x in enumerate(inner)) + (0,)*5
    a = ideal_masks(mu)
    rank = wt[a & 4095] + wt[a >> 12] + 12*pop[a >> 12] - sum(mu)
    order = np.argsort(rank, kind="stable")
    a, rank = a[order], rank[order]
    del order
    mmax = sum(upper)-sum(mu)
    cuts = rank.searchsorted(np.arange(mmax+2))
    loc = np.full(int(a.max())+1, -1, dtype=np.int32)
    loc[a] = np.arange(len(a), dtype=np.int32)
    ep = loc[[mask(b) for b in ends]]
    assert (ep >= 0).all() and a[0] == mask(mu)
    # Raising part q adds a cell. Its row is one plus the number
    # of larger parts; q=0 appends a new bottom row.
    edges = []
    for q in range(upper[0]):
        bit = 1 << max(0,q-1)
        test = (a & (3*bit)) == bit if q else (a & 1) == 0
        src = np.flatnonzero(test).astype(np.int32)
        nxt = a[src]+bit
        ok = nxt < len(loc)
        src, nxt = src[ok], nxt[ok]
        dst = loc[nxt]
        ok = dst >= 0
        src, dst = src[ok], dst[ok]
        h = a[src] >> q
        ri = pop[h & 4095] + pop[h >> 12]
        for i in range(len(upper)):
            if not mu[i] <= q < upper[i]:
                continue
            take = ri == i
            u, v = src[take], dst[take]
            if len(u):
                offsets = u.searchsorted(cuts)
                edges.append((i,q,u,v,offsets))
    edges.sort(key=lambda e:e[:2])
    nstates = len(a)
    del loc, a, rank
    v = np.ones(nstates, dtype=object)
    v[0] = 0
    data = [[0]*len(ends), v[ep].tolist()]
    for k in range(2,mmax+1):
        w = v.copy()
        for _,_,u,z,off in edges:
            h = off[k-1]
            if h < len(u):
                w[z[h:]] += w[u[h:]]
        cut = cuts[k]
        w[cut:] -= v[cut:]
        w[:cut] = 0
        v = w
        data.append(v[ep].tolist())
    return mu, nstates, list(zip(*data))

def analyze(s,mu,nstates,vectors):
    linear, gaps = {}, {}
    total = nonpos = 0
    for p,lam,c in zip(params,ends,vectors):
        m = sum(lam)-sum(mu)
        assert c[m] > 0 and not any(c[m+1:]) and c[1] == 1
        c = c[:m+1]
        S = sum((1 if k%2 else -1)*(D//k)*c[k] for k in range(1,m+1))
        ell = linear[p] = Fraction(S,D)
        if s == 0 and p == params[0]:
            print("seed:", "Omega(2) =", 2+c[2], "linear =", ell, flush=True)
            assert (2+c[2],ell) == (372272,Fraction(1,14486550))
        for j in range(1,m+1):
            a = sum(x*y for x,y in zip(c[j:],weights[j]))
            if j == 1:
                assert a*D == S*F
            if a <= 0:
                nonpos += 1
            if a < 0:
                print("NEGATIVE", "lambda",lam,"mu",mu[:7],"degree",j,
                      "coefficient",Fraction(a,F),"c_0,...,c_m",c, flush=True)
                return False
        total += m
        # Coefficients of (1-x)^(m+1) sum_t Omega(t)x^t are A_d at x^(d+1).
        A = [sum((-1)**(d+1-k)*comb(m-k,d+1-k)*c[k]
                 for k in range(1,d+2)) for d in range(m)]
        assert min(A) >= 0 and sum(A) == c[m]
        E = sum(A[d]*factorial(d)*factorial(m-1-d) for d in range(0,m,2))
        O = sum(A[d]*factorial(d)*factorial(m-1-d) for d in range(1,m,2))
        assert Fraction(E-O,factorial(m)) == ell
        gaps[p] = Fraction(E-O,E)
    lo, hi, close = min(params,key=linear.get), max(params,key=linear.get), min(params,key=gaps.get)
    moves = []
    for i in range(4):
        diffs = [linear[q]-v for p,v in linear.items()
                 if (q := p[:i]+(p[i]+1,)+p[i+1:]) in linear]
        moves.append((sum(x<0 for x in diffs),sum(x==0 for x in diffs),sum(x>0 for x in diffs)))
    print("suffix",s,"ideals",nstates,"degrees_checked",total,"nonpositive",nonpos,
          "min",lo,str(linear[lo]),"max",hi,str(linear[hi]),
          "closest_descent_gap",close,str(gaps[close]),"its_linear",str(linear[close]),
          "outer_moves_(decrease,equal,increase)",moves,flush=True)
    return True

start = monotonic()
last = 0
for s in range(8):
    if s and monotonic()-start + 1.6*last > 250:
        print("next_suffix",s,flush=True)
        break
    tick = monotonic()
    mu, nstates, vectors = sweep(s)
    if not analyze(s,mu,nstates,vectors):
        break
    last = monotonic()-tick
    print("seconds",round(last,2),flush=True)
```
