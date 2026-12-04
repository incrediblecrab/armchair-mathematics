```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm, prod
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Every nonempty row uses a cell, so rank 14 suffices for these contents.
# Generate ballot words once. A cut pattern gives a ballot row array iff
# every strict increase in the reading word occurs at a cut.
def word_catalog(mu):
    N, k = sum(mu), len(mu)
    words, required = [], []
    def visit(w, u, mask):
        if len(w) == N:
            words.append(w)
            required.append(mask)
            return
        for j in range(k):
            if u[j] < mu[j] and (j == 0 or u[j] < u[j-1]):
                bit = 1 << (len(w)-1) if w and w[-1] < j else 0
                u[j] += 1
                visit(w+(j,), u, mask|bit)
                u[j] -= 1
    visit((), [0]*k, 0)
    w = np.asarray(words, dtype=np.int8)
    pref = np.zeros((len(w), N+1, k), dtype=np.int8)
    for j in range(k):
        pref[:,1:,j] = (w == j).cumsum(axis=1)
    return np.asarray(required, dtype=np.int32), pref

def slack(x, g):
    a, b = x.cumsum(0), x.cumsum(1)
    return np.concatenate((x.ravel(), ((a-x)[:,:-1]-a[:,1:]).ravel(),
                           (np.array(g)[:,None]+(b-x)[:-1]-b[1:]).ravel()))

@lru_cache(None)
def normals(n,k):
    cols = []
    for i in range(n-1):
        for j in range(k-1):
            x = np.zeros((n,k), dtype=np.int64)
            x[i,j] = x[-1,-1] = 1
            x[i,-1] = x[-1,j] = -1
            cols.append(slack(x,(0,)*(n-1)))
    return np.stack(cols, axis=1)

def rank_mod(w):
    a = w.copy() % 1009
    r = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[r:,j])
        if len(nz):
            s = r+int(nz[0])
            a[[s,r]] = a[[r,s]]
            v = a[r+1:,j:j+1] * pow(int(a[r,j]),-1,1009) % 1009
            a[r+1:] = (a[r+1:] - v*a[r]) % 1009
            r += 1
    return r

@lru_cache(120000)
def plane(n,k,key,h):
    mat = normals(n,k)
    active = np.unpackbits(np.frombuffer(key,dtype=np.uint8),
                           count=len(mat)).astype(bool)
    w = np.unique(mat[active], axis=0)
    w = w[w.any(axis=1)]
    if rank_mod(w) != (n-1)*(k-1)-h:
        return False
    if not len(w):
        return True
    res = linprog(np.ones(len(w)), A_eq=w.T, b_eq=np.zeros(w.shape[1]),
                  bounds=(1,None), method="highs")
    if not res.success:
        return False
    f = [Fraction(float(t)).limit_denominator(100000) for t in res.x]
    den = lcm(*(v.denominator for v in f))
    z = np.array([v.numerator*(den//v.denominator) for v in f], dtype=object)
    return min(z)>0 and not (w.astype(object).T @ z).any()

def classify(x,g):
    s = np.stack([slack(a,g) for a in x])
    assert np.min(s) >= 0
    mid = next((i for i in range(3) if np.array_equal(3*x[i],x.sum(0))),None)
    h = 2 if mid is None else 1
    if not plane(*x.shape[1:], np.packbits((s==0).all(axis=0)).tobytes(), h):
        return h,False
    if h == 2:
        return h,all(((s[i]>0)&(s[(i+1)%3]==0)&(s[(i+2)%3]==0)).any()
                     for i in range(3))
    i,j = [t for t in range(3) if t != mid]
    return h,bool(((s[i]==0)&(s[j]>0)).any() and ((s[j]==0)&(s[i]>0)).any())

def doubled(d,mu,g):
    target = tuple(2*v for v in mu)
    @lru_cache(None)
    def rows(n,caps):
        if len(caps)==1:
            return ((n,),) if 0<=n<=caps[0] else ()
        return tuple((v,)+w for v in range(max(0,n-sum(caps[1:])),min(n,caps[0])+1)
                     for w in rows(n-v,caps[1:]))
    @lru_cache(None)
    def go(i,u,last):
        if i==len(d):
            return int(u==target)
        caps = (target[0]-u[0],)+tuple(min(target[j]-u[j],u[j-1]-u[j])
                                        for j in range(1,len(mu)))
        ans = 0
        for v in rows(2*d[i],caps):
            if i and any(sum(v[:j+1])-sum(last[:j])>2*g[i-1]
                         for j in range(len(mu))):
                continue
            ans += go(i+1,tuple(a+b for a,b in zip(u,v)),v)
        return ans
    return go(0,(0,)*len(mu),())

def one_order(mu,cuts,catalog,c,examples,pending):
    k, N = len(mu),sum(mu)
    d = tuple(b-a for a,b in zip((0,)+cuts,cuts+(N,)))
    n = len(d)
    low = tuple(max(0,b-a) for a,b in zip(d,d[1:]))
    shape = tuple(b-l+1 for b,l in zip(d[1:],low))
    c["orders"] += 1
    c["gap_profiles"] += prod(shape)
    req,pref = catalog
    cutmask = sum(1<<(j-1) for j in cuts)
    ids = np.flatnonzero((req & ~cutmask)==0)
    if len(ids)<3:
        return
    x = np.diff(pref[ids[:,None], (0,)+cuts+(N,), :], axis=1)
    p = x.cumsum(2,dtype=np.int8)
    t = np.maximum((p[:,1:]-(p-x)[:,:-1]).max(2),np.array(low,dtype=np.int8))-low
    code = np.ravel_multi_index(t.T,shape)
    hist = np.bincount(code,minlength=prod(shape)).reshape(shape)
    for i in range(n-1):
        hist = hist.cumsum(i)
    hit = hist==3
    if not hit.any():
        return
    c["base_three"] += int(hit.sum())
    maximal = hit.copy()
    for i in range(n-1):
        view = np.moveaxis(maximal,i,0)
        view[:-1] &= ~np.moveaxis(hit,i,0)[1:]
    masks = [[int.from_bytes(np.packbits(t[:,i]<=v,bitorder="little"),"little")
              for v in range(a)] for i,a in enumerate(shape)]
    cert = {1:np.zeros(shape,dtype=bool),2:np.zeros(shape,dtype=bool)}
    for index in np.argwhere(maximal):
        index = tuple(map(int,index))
        g = tuple(v+l for v,l in zip(index,low))
        mask = (1<<len(x))-1
        for i,v in enumerate(index):
            mask &= masks[i][v]
        assert mask.bit_count()==3
        ids = []
        while mask:
            b = mask & -mask
            ids.append(b.bit_length()-1)
            mask -= b
        a = x[ids].astype(np.int64)
        h,ok = classify(a,g)
        c["maximal",h,ok] += 1
        lam = tuple(sum(g[i:]) for i in range(n))
        nu = tuple(v+l for v,l in zip(d,lam))
        if ok:
            cert[h][index] = True
            examples.setdefault((mu,h),(lam,mu,nu,g,a.tolist()))
        else:
            h2 = doubled(d,mu,g)
            c["uncertified_H2",h,h2] += 1
            if len(pending)<10:
                pending.append((d,mu,g,h,h2))
            if h2 not in (5,6):
                print("COUNTEREXAMPLE:",lam,mu,nu,"gaps",g,"base arrays",a.tolist(),
                      "exact H(2)",h2,flush=True)
                raise SystemExit
    for h,v in cert.items():
        for i in range(n-1):
            v = np.flip(np.logical_or.accumulate(np.flip(v,i),axis=i),i)
        cert[h] = hit & v
        c["covered",h] += int(cert[h].sum())
    assert not (cert[1]&cert[2]).any()
    c["unresolved"] += int((hit & ~(cert[1]|cert[2])).sum())

def run(first_n=1,first_order=1):
    start = monotonic()
    contents = ((6,5,2,1),(6,5,3))
    catalogs = {mu:word_catalog(mu) for mu in contents}
    print("ballot words:",{mu:len(v[0]) for mu,v in catalogs.items()},flush=True)
    total = {mu:Counter() for mu in contents}
    examples,pending = {},[]
    for n in range(first_n,15):
        stats = {mu:Counter() for mu in contents}
        orders = list(combinations(range(1,14),n-1))
        lo = first_order if n==first_n else 1
        for pos,cuts in enumerate(orders[lo-1:],lo):
            for mu in contents:
                one_order(mu,cuts,catalogs[mu],stats[mu],examples,pending)
            if monotonic()-start>265:
                break
        for mu in contents:
            total[mu].update(stats[mu])
        print("nonempty rows",n,"orders",lo,pos,"of",len(orders),"seconds",
              round(monotonic()-start,1),
              "by content (base three, segment, triangle, unresolved)",
              [tuple(stats[m][key] for key in ("base_three",("covered",1),
                                                ("covered",2),"unresolved"))
               for m in contents],flush=True)
        if monotonic()-start>265:
            break
    for mu,c in total.items():
        print("TOTAL",mu,dict(c))
    print("examples (lambda,mu,nu,g,three row arrays)",examples)
    print("unresolved examples (d,mu,g,h,H2)",pending)

run()
```
