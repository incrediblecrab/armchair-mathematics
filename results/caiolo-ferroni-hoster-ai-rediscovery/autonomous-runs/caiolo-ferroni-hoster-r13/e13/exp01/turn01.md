```python
from functools import cache
from math import comb, gcd
from fractions import Fraction
from collections import Counter
import numpy as np

s = t = 3
k = 2
m = s+t+k
P = (1 << m)-1
A, B = 7, 56
def br(u):
    return min(2, (u&A).bit_count()) + min(2, (u&B).bit_count()) + (u>>6).bit_count()

planes = [u for u in range(P) if br(u) >= 4 and
          all(br(u | 1<<i) > br(u) for i in range(m) if not u>>i&1)]
compat = [sum(1<<j for j,v in enumerate(planes) if j>i and br(u&v)<=2)
          for i,u in enumerate(planes)]

def packings(avail, chosen=()):
    yield chosen
    while avail:
        bit = avail & -avail
        i = bit.bit_length()-1
        avail ^= bit
        yield from packings(avail & compat[i], chosen+(i,))
packs = list(packings((1<<len(planes))-1))
print("planes", len(planes), "feasible selections by cardinality",
      sorted(Counter(map(len,packs)).items()), flush=True)

def rank_setup(sizes):
    n = sum(sizes)
    masks = np.arange(1<<n, dtype=np.int32)
    remaining = np.zeros(1<<n, dtype=np.int32)
    off = 0
    for i,a in enumerate(sizes):
        group = ((1<<a)-1)<<off
        remaining |= ((masks & group)!=group).astype(np.int32)<<i
        off += a
    card = np.array([i.bit_count() for i in range(1<<n)], dtype=np.int16)
    base = np.array([min(4,br(i)) for i in range(P+1)], dtype=np.int16)
    def dual(selected):
        primal = base.copy()
        for h in selected:
            inside = np.array([(i&h)==i for i in range(P+1)])
            primal[inside] = np.minimum(primal[inside],3)
        return card - 4 + primal[remaining]
    return n,dual

def flat_mask(rho,n):
    fl = np.ones(1<<n, dtype=bool)
    for i in range(n):
        block = 1<<i
        view = fl.reshape(-1,2,block)
        rv = rho.reshape(-1,2,block)
        view[:,0,:] &= rv[:,0,:] != rv[:,1,:]
    return fl

def geometric_sum(v, length):
    ans = v.cumsum(axis=-1)
    if length < v.shape[-1]:
        ans[...,length:] -= v.cumsum(axis=-1)[...,:-length]
    return ans

def all_gammas(rho,n,ranks):
    # Propositions 4.6-4.7: first row of D^{-1}, then multiply by A.
    fl = flat_mask(rho,n)
    width = (max(ranks)-1)//2+1
    zetas, totals = [], []
    for d in range(max(ranks)):
        ids = np.flatnonzero(fl & (rho==d))
        val = np.zeros((len(ids),width), dtype=np.int64)
        if d==0:
            assert len(ids)==1
            val[0,0]=1
        for j,z in enumerate(zetas):
            val += (-1)**(d-j+1)*geometric_sum(z[ids],d-j+1)
        totals.append(val.sum(axis=0))
        z = np.zeros((1<<n,width), dtype=np.int64)
        z[ids] = val
        for i in range(n):
            v = z.reshape(-1,2,1<<i,width)
            v[:,1] += v[:,0]
        zetas.append(z)
    result = {}
    for r in ranks:
        h = sum((-1)**(r-j+1)*geometric_sum(totals[j],r-j)
                for j in range(r))
        g = []
        for j in range((r-1)//2+1):
            g.append(int(h[j])-sum(a*comb(r-1-2*i,j-i) for i,a in enumerate(g)))
        result[r] = tuple(g)
    return result

def expand(g,r):
    return tuple(sum(a*comb(r-1-2*i,j-i) for i,a in enumerate(g)
                     if 0<=j-i<=r-1-2*i) for j in range(r))

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p: return []
    d = gcd(*p)
    return [v//d for v in p]

@cache
def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        while a and len(a)>=len(b):
            shift = len(a)-len(b)
            lc = a[-1]*(1 if b[-1]>0 else -1)
            a = [abs(b[-1])*x for x in a]
            for i,y in enumerate(b): a[i+shift] -= lc*y
            a = primitive(a)
        a,b = b,[-x for x in a]
    # The last polynomial is gcd(p,p'); even for nonsquarefree p this
    # Sturm chain counts distinct roots between nonroot endpoints.
    def variation(vals):
        signs = [x>0 for x in vals if x]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    v = tuple(variation(vals) for vals in (
        [p[-1]*(-1)**(len(p)-1) for p in seq],
        [p[0] for p in seq], [p[-1] for p in seq]))
    return len(g)-len(seq[-1]),v

def interval_kernel(rho,n,r):
    rho = np.minimum(rho,r)
    flats = flat_mask(rho,n)
    full = (1<<n)-1
    H = {full:(1,)}
    for s0 in reversed(np.flatnonzero(flats)[:-1].tolist()):
        dmax = int(r-rho[s0])
        out = [0]*dmax
        mu = {0:1}
        outside = full ^ s0
        u = 0
        while u != outside:
            u = (u-outside)&outside
            t0 = s0|u
            if not flats[t0]: continue
            d = int(rho[t0]-rho[s0])
            p = [0]*(d+1)
            w = u
            while w:
                w = (w-1)&u
                if w in mu:
                    p[int(rho[s0|w]-rho[s0])] += mu[w]
            mu[u] = p[d] = -sum(p)
            acc = 0
            for i in range(d):
                acc -= (-1)**d * p[i]
                for j,a in enumerate(H[t0]):
                    out[i+j] += acc*a
        H[s0] = tuple(out)
    return H[min(H)]

profiles = [(2,1,1,1,1,1,1,1), (2,1,1,1,2,1,1,1),
            (2,1,1,1,2,1,2,1), (4,1,1,2,1,1,1,1),
            (1,1,1,1,1,1,4,2)]
shared = (A | (1<<3) | (1<<6), A | (1<<4) | (1<<7))
for sizes in profiles:
    n,dual = rank_setup(sizes)
    ranks = list(range(5,n-3))
    base = all_gammas(dual(()),n,ranks)
    singles = [all_gammas(dual((h,)),n,ranks) for h in planes]
    for r in ranks:
        g0 = base[r]
        delta = [tuple(x-y for x,y in zip(sg[r],g0)) for sg in singles]
        distinct = set()
        best = None
        for pack in packs:
            g = tuple(v+sum(delta[i][j] for i in pack) for j,v in enumerate(g0))
            if g in distinct: continue
            distinct.add(g)
            sf,vs = sturm(g)
            if g[0]<=0 or vs[0]-vs[1]!=sf:
                chosen = [planes[i] for i in pack]
                hh = interval_kernel(dual(chosen),n,r)
                assert hh==expand(g,r)
                print("HIT",sizes,r,chosen,g,hh,sturm(hh),flush=True)
                raise SystemExit
            if len(g)==3:
                ratio = Fraction(g[1]**2,4*g[0]*g[2])
                if best is None or ratio<best[0]:
                    best = (ratio,g,tuple(planes[i] for i in pack))
        print("sizes",sizes,"r",r,"distinct gamma",len(distinct),
              "minimum b^2/(4ac), gamma, plane masks" if best else "all Sturm passed",
              best if best else "",flush=True)
    if sizes==profiles[2]:
        r = 7
        idx = [planes.index(h) for h in shared]
        pred = tuple(singles[idx[0]][r][j]+singles[idx[1]][r][j]-v
                     for j,v in enumerate(base[r]))
        hh = interval_kernel(dual(shared),n,r)
        assert hh==expand(pred,r)
        print("shared-line kernel checkpoint",sizes,shared,r,"baseline",base[r],
              "singles",[singles[i][r] for i in idx],"combined",pred,
              "H*",hh,"square-free degree, variations",sturm(hh),flush=True)
```
