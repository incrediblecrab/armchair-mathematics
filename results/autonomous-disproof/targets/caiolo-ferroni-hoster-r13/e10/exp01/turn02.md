```python
from itertools import product
from fractions import Fraction
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

# Enumerate the entire Ingleton-violating region through small total ranks,
# not just the tables reachable in a prescribed number of unit moves.
V = tuple(0 if s == 0 else 2 if s.bit_count() == 1 else
          3 if s.bit_count() == 2 and s != 12 else 4 for s in range(16))
def uniform(k, mask):
    return tuple(min(k, (s & mask).bit_count()) for s in range(16))
gen = ([uniform(1, s) for s in (1,2,4,8,5,9,6,10,7,11,15)] +
       [uniform(2,13), uniform(2,14), uniform(3,15)])
def mi(p, a, b, c=0):
    return p[a|c]+p[b|c]-p[c]-p[a|b|c]
def violation(p, a=1, b=2, c=4, d=8):
    return mi(p,a,b)-mi(p,a,b,c)-mi(p,a,b,d)-mi(p,c,d)

# Unimodularity and facet membership certify completeness over the integers.
M = sp.Matrix.hstack(*(sp.Matrix(p[1:]) for p in [V]+gen))
U = M.inv()
units = [tuple(int(i==j) for i in range(16)) for j in range(1,16)]
facets = {tuple(p[15]-p[15^i] for p in units) for i in (1,2,4,8)}
for a in (1,2,4,8):
    for b in (1,2,4,8):
        if a < b:
            for c in range(16):
                if not c & (a|b):
                    facets.add(tuple(mi(p,a,b,c) for p in units))
assert abs(M.det()) == 1 and tuple(U.row(0)) == tuple(map(violation, units))
assert all(tuple(U.row(i)) in facets for i in range(1,15))
assert all(p[a]+p[b] >= p[a|b]+p[a&b] and p[a] <= p[a|b]
           for p in [V]+gen for a in range(16) for b in range(16))
print("Verified exact cone basis; generator ranks:", [p[-1] for p in [V]+gen],
      flush=True)

maps = []
for ab, cd in product((False, True), repeat=2):
    bits = ((2,1) if ab else (1,2)) + ((8,4) if cd else (4,8))
    maps.append(tuple(sum(bits[i] for i in range(4) if (s>>i)&1)
                      for s in range(16)))
def multisets(left, start=0):
    if not left:
        yield ()
    for i in range(start,len(gen)):
        if gen[i][-1] <= left:
            for tail in multisets(left-gen[i][-1],i):
                yield (i,)+tail
def tables(r):
    for h in range(1,r//4+1):
        for inds in multisets(r-4*h):
            p = tuple(h*V[s]+sum(gen[i][s] for i in inds) for s in range(16))
            if all(p <= tuple(p[j] for j in m) for m in maps[1:]):
                yield p

L = [[1], [1]]
for j in range(2,16):
    a = L[-1]+[0]*(j//2+1-len(L[-1]))
    for k,c in enumerate(L[-2]):
        a[k+1] -= c
    L.append(a)

@lru_cache(maxsize=32)
def rank_inputs(d):
    u = np.indices(tuple(t+1 for t in d))
    outside = [sum(u[i] for i in range(4) if not (s>>i)&1) for s in range(16)]
    lift = np.ix_(*(np.minimum(np.arange(2*t),t) for t in d))
    return outside, lift

LIMIT = 2**62-1
def norm(a):
    return max(int(a.max()),-int(a.min()))
def weights(p, dtype=np.int64):
    d = tuple(p[1<<i] for i in range(4))
    r = p[15]
    outside,lift = rank_inputs(d)
    rk = np.full(tuple(t+1 for t in d),r,dtype=int)
    for s in range(16):
        np.minimum(rk,p[s]+outside[s],out=rk)
    ok = np.ones(rk.shape,dtype=bool)
    for i in range(4):
        t = rk.swapaxes(0,i)
        ok.swapaxes(0,i)[:-1] &= t[:-1] < t[1:]
    rank = np.where(ok,rk,-1)[lift]
    rows = [np.flatnonzero(rank.ravel()==k) for k in range(r+1)]
    D = (r-1)//2
    acc = np.zeros((rank.size,D+1),dtype=dtype)
    acc[rows[0],0] = 1
    out = np.zeros((len(rows[-1]),D+1),dtype=dtype)
    assert len(rows[0]) == 1 and len(rows[-1]) == np.prod(d)
    for h in range(r):
        width = h//2+1
        z = np.zeros((rank.size,width),dtype=dtype)
        z[rows[h]] = acc[rows[h],:width]
        z = z.reshape(rank.shape+(width,))
        # Binomial zeta transform: each full coordinate stores the coefficients
        # of binom(n_i-d_i,s); ordinary -> full uses Vandermonde's identity.
        for i,t in enumerate(d):
            u = z.swapaxes(0,i)
            if dtype != object and (1+2**t)*norm(u) > LIMIT:
                raise OverflowError
            v = u.copy()
            for b in range(t):
                for j in range(b):
                    v[b] += comb(b,j)*u[j]
                for j in range(b,t):
                    v[t+b] += comb(t,j-b)*u[j]
            z = v.swapaxes(0,i)
        z = z.reshape(-1,width)
        for k in range(h+1,r+1):
            v = z[rows[k]]
            target = out if k==r else acc[rows[k]]
            a = L[k-h-int(k==r)]
            if dtype != object and norm(target)+norm(v)*sum(map(abs,a)) > LIMIT:
                raise OverflowError
            sign = 1 if (k-h)%2 else -1
            for j,c in enumerate(a):
                target[:,j:j+width] += (sign*c)*v
            if k!=r:
                acc[rows[k]] = target
    return out, d

# Search for whole *bands* of exact common separators. An internal band
# [a,b] certifies that the adjacent gamma-root magnitudes have ratio > b/a.
grid = sorted({Fraction(j,4)*Fraction(2)**k for j in (4,5,6,7)
               for k in range(-9,6)})
@lru_cache(None)
def evaluation(D):
    return np.array([[(-t.numerator)**j*t.denominator**(D-j) for t in grid]
                     for j in range(D+1)],dtype=object)
def signmasks(W):
    D = W.shape[1]-1
    E = evaluation(D)
    if W.dtype != object and norm(W)*max(abs(E).sum(axis=0)) <= LIMIT:
        vals = W @ E.astype(np.int64)
    else:
        vals = W.astype(object) @ E
    assert min(W[:,0])>=0 and min(W[:,-1])>=0 and min(W[0,0],W[0,-1])>0
    return np.array([np.all(vals>=0,axis=0)&(vals[0]>0),
                     np.all(vals<=0,axis=0)&(vals[0]<0)])
def bands(m,D):
    points = [(0,Fraction(0))]
    for j,t in enumerate(grid):
        for s in (0,1):
            if m[s,j]:
                points.append((s,t))
    points.append((D%2,None))
    runs = []
    for s,t in points:
        if runs and runs[-1][0]==s:
            runs[-1][2]=t
        else:
            runs.append([s,t,t])
    return runs

def specialize(W,d,extras):
    a = W.astype(object).reshape(d+(W.shape[-1],))
    for m in extras:
        a = sum(comb(m,j)*a[j] for j in range(min(m+1,len(a))))
    return tuple(map(int,a))
def expand(g,r):
    return tuple(sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)
                     if j<=i<=r-1-j) for i in range(r))
def sturm(H):
    x = sp.Symbol("x")
    f = sp.Poly.from_list(H[::-1],x,domain=sp.QQ).sqf_part()
    seq = f.sturm()
    def variations(values):
        a = [sp.sign(v) for v in values if v]
        return sum(x!=y for x,y in zip(a,a[1:]))
    return (f.degree(),variations(q.LC()*(-1)**q.degree() for q in seq),
            variations(q.eval(0) for q in seq),variations(q.LC() for q in seq),
            f.eval(0)==0)

start=monotonic()
for r in range(4,11):
    D=(r-1)//2
    T=list(tables(r))
    m=np.ones((2,len(grid)),dtype=bool)
    n=miss=nonzero=big=0
    worst=None
    for p in T:
        if monotonic()-start > 235:
            break
        try:
            W,d=weights(p)
        except OverflowError:
            W,d=weights(p,object)
            big+=1
        n+=1
        nonzero+=int(np.count_nonzero(W.any(axis=1)))
        local=signmasks(W)
        m &= local
        runs=bands(local,D)
        if len(runs)!=D+1:
            miss+=1
            if miss<=2:
                print("NO GRID CERTIFICATE",p,flush=True)
            for e in product((0,3,80),repeat=4):
                g=specialize(W,d,e)
                rr=np.roots(g[::-1])
                if any(abs(q.imag)>1e-8 or q.real>=0 for q in rr):
                    H=expand(g,r)
                    nclass=tuple(a+b for a,b in zip(d,e))
                    print("REBUILD FROM KERNEL BEFORE CLAIMING FAILURE",
                          p,nclass,H,sturm(H),flush=True)
        elif D>=2:
            ratio=min(b/a for _,a,b in runs[1:-1])
            if worst is None or ratio<worst[0]:
                worst=(ratio,p)
    common=bands(m,D)
    print("rank",r,"canonical tables",n,"of",len(T),"nonzero weights",nonzero,
          "local misses",miss,"bigint fallbacks",big,"common sign bands",
          [(('+' if s==0 else '-'),str(a),str(b) if b is not None else 'inf')
           for s,a,b in common],
          "smallest individual certified gap ratio",
          (str(worst[0]),worst[1]) if worst else None,
          "elapsed",round(monotonic()-start,1),flush=True)
    if n<len(T):
        break
```
