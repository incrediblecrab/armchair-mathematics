```python
from math import comb
from itertools import product, combinations
from functools import cache
from collections import Counter, defaultdict
from time import monotonic
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

P = 2470802868028531
start = monotonic()

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def test(cuts):
    left = tuple(sorted(30-k for k in cuts if k<30))
    right = tuple(sorted(k-30 for k in cuts if k>30))
    lens = tuple(b-a for ks in (left,right) for a,b in zip((0,)+ks,ks))
    stops = left+right
    begin = tuple(-1 if j in (0,len(left)) else j-1 for j in range(len(stops)))
    heights = []
    trace = []
    W = []
    typ = []
    products = []
    for counts in product(*(range(n+1) for n in lens)):
        hs = []
        for j,c in enumerate(counts):
            hs.append(c+(hs[begin[j]] if begin[j]>=0 else 0))
        mult = 1
        for n,c in zip(lens,counts):
            mult *= C(n,c)
        l = left[-1] if left else 0
        b = right[-1] if right else 0
        lc,bc = sum(counts[:len(left)]),sum(counts[len(left):])
        def val(a,f):
            return mult*C(30-l,a-lc)*C(32-b,f-bc)
        pw = Counter()
        for a in range(10):
            for f in range(11):
                v = val(a,f)
                if v:
                    pw[min(2,9-a),min(2,10-f)] += v
        products.extend((u,v,tuple(hs),counts,w) for (u,v),w in pw.items())
        extra = max(2*h-k for h,k in zip(hs,stops))
        ow = Counter()
        for r in range(29,34):
            for d in (1,2):
                x = max(21,r-10)-d
                a,f = 30-x,r-x
                v = val(a,f)
                if extra>=2*d and v:
                    ow[min(2,9-a),min(2,10-f)] += v
        for uv,w in ow.items():
            typ.append(uv)
            W.append(w)
            heights.append(hs)
            trace.append(counts)
    assert sum(t[-1] for t in products)==P
    if not W:
        return ("empty",)
    n = len(W)
    if n>1000:
        return ("profile budget",n)
    H,O = np.array(heights,np.int16),np.array(trace,np.int16)
    u,v = np.array(typ,np.int16).T
    W = np.array(W,np.int64)
    def fail(U,V,J):
        t = -np.minimum(u[:,None]+U,v[:,None]+V)
        F = t>0
        for j,k in enumerate(stops):
            F &= H[:,None,j]+J[:,j]-k<t
        return F
    I,J = np.where(np.triu(fail(u,v,H),1))
    t = -np.minimum(u[I]+u[J],v[I]+v[J])
    margins = [t if h<0 else t-H[I,h]-H[J,h]+stops[h] for h in begin]

    # Sample outsider defects opposite product defects within each
    # interval, including the two unobserved tails. For two outsiders,
    # use opposite orders inside each part of the product partition.
    # Their mutual peak <= start excess + common ones. The unobserved
    # tail needs no enumeration: counted backwards its peak is <= end
    # excess + common zeros. Common zeros <= max(product defects there,
    # combined outsider zeros minus tail length). Product defects <=10,
    # and end excess is at least 12 below threshold; the other term is
    # taken care of by the already-tested start of the tail.
    U = np.array([a for a,b,h,c,w in products],np.int16)
    V = np.array([b for a,b,h,c,w in products],np.int16)
    ph = np.array([h for a,b,h,c,w in products],np.int16)
    F = fail(U,V,ph)
    @cache
    def pairs(c):
        good = np.ones(len(I),bool)
        for j,(N,b) in enumerate(zip(lens,c)):
            a = np.minimum(O[:,j],N-b)
            z = O[:,j]-a
            peaks = np.maximum(0,a[I]+a[J]-(N-b))+np.maximum(0,z[I]+z[J]-b)
            good &= peaks<margins[j]
        return good
    sig = Counter()
    for col,(_,_,_,c,w) in enumerate(products):
        ok = F[:,col]
        if ok.any():
            joint = pairs(c)&ok[I]&ok[J]
            sig[np.packbits(ok).tobytes(),np.packbits(joint).tobytes()] += w
    pairs.cache_clear()
    del F
    single,paired,pwt = [],[],[]
    for (a,b),w in sig.items():
        single.append(np.flatnonzero(np.unpackbits(np.frombuffer(a,np.uint8),count=n)))
        paired.append(np.flatnonzero(np.unpackbits(np.frombuffer(b,np.uint8),count=len(I))))
        pwt.append(w)
    m = len(pwt)
    pwt = np.array(pwt,np.int64)
    selected = [set() for _ in range(m)]
    den = 1<<43
    for it in range(35):
        if monotonic()-start>242:
            return ("time budget",n,m,it)
        col1,col2,prodcol = [],[],[]
        for j,(s,ps) in enumerate(zip(single,selected)):
            use = sorted(ps)
            col1.extend(s)
            col2.extend([-1]*len(s))
            col1.extend(I[use])
            col2.extend(J[use])
            prodcol.extend([j]*(len(s)+len(use)))
        x,y,b = (np.array(a,np.int32) for a in (col1,col2,prodcol))
        N = len(b)
        if N>130000:
            return ("column budget",n,m,N)
        idx = np.arange(N)
        two = y>=0
        mat = coo_matrix((np.r_[-pwt[b]/W[x],-pwt[b[two]]/W[y[two]],np.ones(N+n)],
                          (np.r_[x,y[two],n+b,np.arange(n)],
                           np.r_[idx,idx[two],idx,np.full(n,N)])),shape=(n+m,N+1)).tocsr()
        cost = np.zeros(N+1)
        cost[-1] = -1
        sol = linprog(cost,A_ub=mat,b_ub=np.r_[np.zeros(n),np.ones(m)],
                      bounds=(0,None),method="highs",options={"time_limit":18})
        if not sol.success:
            return ("solver limit",n,m,it,N)
        if sol.x[-1]>=1-1e-8:
            f = [max(0,round(float(z)*den)) for z in sol.x[:-1]]
            paid = [0]*n
            bounds = np.searchsorted(b,np.arange(m+1))
            for j,(lo,hi) in enumerate(zip(bounds,bounds[1:])):
                over = sum(f[lo:hi])-den
                if over>0:
                    f[max(range(lo,hi),key=f.__getitem__)]-=over
                assert min(f[lo:hi])>=0 and sum(f[lo:hi])<=den
                w = int(pwt[j])
                for e in range(lo,hi):
                    if f[e]:
                        paid[x[e]]+=w*f[e]
                        if two[e]:
                            paid[y[e]]+=w*f[e]
            ratio = min(Fraction(a,int(w)*den) for a,w in zip(paid,W))
            if ratio>=1:
                return ("certified",str(ratio),n,m,it,N,int(W.sum()))
        mu = -sol.ineqlin.marginals[:n]/W
        prices = -sol.ineqlin.marginals[n:]
        add = 0
        for j,ps in enumerate(paired):
            if not len(ps):
                continue
            gain = pwt[j]*(mu[I[ps]]+mu[J[ps]])-prices[j]
            pos = np.flatnonzero(gain>1e-9)
            if len(pos):
                best = pos[np.argsort(gain[pos])[-6:]]
                old = len(selected[j])
                selected[j].update(map(int,ps[best]))
                add += len(selected[j])-old
        if not add:
            return ("uncertified",n,m,it,N,float(sol.x[-1]))
    return ("iteration budget",n,m,N)

ks = (22,24,26,28,32,34,36,38,40)
schedule = [(26,28,32,34),(28,32,34,36),(26,28,32,34,36)]
schedule += sorted(combinations(ks,3),key=lambda c:(sum(abs(k-30) for k in c),c))
schedule += sorted(combinations(ks,4),key=lambda c:(sum(abs(k-30) for k in c),c))
seen,cert = set(),set()
stats = Counter()
misses = []
for c in schedule:
    if monotonic()-start>237:
        break
    if c in seen:
        continue
    seen.add(c)
    if any(set(c)<=set(d) for d in cert):
        stats["by containment",len(c)] += 1
        continue
    ans = test(c)
    stats[ans[0],len(c)] += 1
    if ans[0] in ("certified","empty"):
        cert.add(c)
    else:
        misses.append((c,ans))
    if len(seen)<=4 or (len(seen)%20==0):
        print("cuts",c,ans,"elapsed",round(monotonic()-start,1),flush=True)
print("totals",dict(stats),"elapsed",round(monotonic()-start,1))
print("maximal certified cut sets",sorted(c for c in cert if not any(set(c)<set(d) for d in cert)))
print("first unresolved",misses[:12])
```
