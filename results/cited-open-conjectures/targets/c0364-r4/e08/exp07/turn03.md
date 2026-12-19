```python
from collections import Counter
from functools import cache, lru_cache
from fractions import Fraction
from itertools import combinations
from math import lcm, prod
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Keep the two proposed contents; now allow EVERY positive rank-eight
# row-length vector of their size, always reconstructing actual gaps.
@cache
def parts(n, caps):
    if len(caps) == 1:
        return ((n,),) if 0 <= n <= caps[0] else ()
    return tuple((a,) + b for a in range(max(0, n-sum(caps[1:])),
                                         min(n, caps[0])+1)
                 for b in parts(n-a, caps[1:]))

@cache
def step(size, mu, u):
    caps = (mu[0]-u[0],) + tuple(min(mu[j]-u[j], u[j-1]-u[j])
                                  for j in range(1,len(mu)))
    return tuple((v, tuple(a+b for a,b in zip(u,v))) for v in parts(size,caps))

@cache
def gap(a,b):
    low = max(0, sum(b)-sum(a))
    p = q = 0
    for v,w in zip(a,b):
        q += w
        low = max(low, q-p)
        p += v
    return low

def arrays(d,mu,g=None):
    @cache
    def tails(i,u,last):
        if i == len(d):
            return ((),) if u == mu else ()
        return tuple((v,)+t for v,w in step(d[i],mu,u)
                     if g is None or not i or gap(last,v) <= g[i-1]
                     for t in tails(i+1,w,() if g is None else v))
    ans = tails(0,(0,)*len(mu),())
    tails.cache_clear()
    return ans

def profiles(x,d):
    grid = tuple(range(max(0,b-a),b+1) for a,b in zip(d,d[1:]))
    if len(x) < 3:
        return {}, prod(map(len,grid))
    prefix = x.cumsum(2)
    theta = (prefix[:,1:] - (prefix-x)[:,:-1]).max(axis=2)
    # The grid already enforces nonnegative gaps and decreasing outer shape.
    mask = [[int.from_bytes(np.packbits(theta[:,i] <= y, bitorder='little'),
                            'little') for y in rg] for i,rg in enumerate(grid)]
    out = {}
    def go(i,bits,g):
        if bits.bit_count() < 3:
            return
        if i == len(grid):
            if bits.bit_count() == 3:
                out[g] = bits
            return
        for y,b in zip(grid[i],mask[i]):
            go(i+1,bits & b,g+(y,))
    go(0,(1<<len(x))-1,())
    return out, prod(map(len,grid))

def slack(x,g):
    a,b = x.cumsum(0),x.cumsum(1)
    return np.concatenate((x.ravel(),((a-x)[:,:-1]-a[:,1:]).ravel(),
                           (np.array(g)[:,None]+(b-x)[:-1]-b[1:]).ravel()))

@cache
def normals(n,k):
    cols = []
    for i in range(n-1):
        for j in range(k-1):
            x = np.zeros((n,k),dtype=np.int64)
            x[i,j] = x[-1,-1] = 1
            x[i,-1] = x[-1,j] = -1
            cols.append(slack(x,(0,)*(n-1)))
    return np.stack(cols,axis=1)

def rank_mod(a):
    p = 1009
    a = a.copy() % p
    r = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[r:,j])
        if len(nz):
            s = r+int(nz[0])
            a[[s,r]] = a[[r,s]]
            v = a[r+1:,j:j+1] * pow(int(a[r,j]),-1,p) % p
            a[r+1:] = (a[r+1:] - v*a[r]) % p
            r += 1
    return r

@lru_cache(maxsize=100000)
def plane(n,k,key,h):
    active = np.unpackbits(np.frombuffer(key,dtype=np.uint8),
                           count=normals(n,k).shape[0]).astype(bool)
    w = np.unique(normals(n,k)[active],axis=0)
    w = w[w.any(axis=1)]
    if rank_mod(w) != (n-1)*(k-1)-h:
        return False
    result = linprog(np.ones(len(w)),A_eq=w.T,b_eq=np.zeros(w.shape[1]),
                     bounds=(1,None),method="highs")
    if not result.success:
        return False
    f = [Fraction(float(t)).limit_denominator(100000) for t in result.x]
    den = lcm(*(v.denominator for v in f))
    z = np.array([v.numerator*(den//v.denominator) for v in f],dtype=object)
    return min(z)>0 and not (w.astype(object).T @ z).any()

def classify(x,g):
    s = np.stack([slack(v,g) for v in x])
    assert np.min(s) >= 0
    mid = next((i for i in range(3) if np.array_equal(3*x[i],x.sum(0))),None)
    h = 2 if mid is None else 1
    tight = np.packbits((s==0).all(axis=0)).tobytes()
    if not plane(*x.shape[1:],tight,h):
        return h,False
    if h == 2:
        return h,all(((s[i]>0)&(s[(i+1)%3]==0)&(s[(i+2)%3]==0)).any()
                     for i in range(3))
    i,j = [z for z in range(3) if z != mid]
    return h,bool(((s[i]==0)&(s[j]>0)).any() and ((s[j]==0)&(s[i]>0)).any())

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def boundary(d,g):
    lam = tuple(sum(g[i:]) for i in range(len(d)))
    return lam,tuple(a+b for a,b in zip(lam,d))

def run(n,contents,offset=0):
    start = monotonic()
    stats = {mu:Counter() for mu in contents}
    unresolved = []
    choices = list(combinations(range(1,14),n-1))
    for pos,cuts in enumerate(choices[offset:], offset+1):
        d = tuple(b-a for a,b in zip((0,)+cuts,cuts+(14,)))
        for mu in contents:
            c = stats[mu]
            base = arrays(d,mu) if max(d) <= mu[0] else ()
            x = np.asarray(base,dtype=np.int64)
            hits,total = profiles(x,d)
            c["gap_profiles"] += total
            c["orders"] += 1
            c["base_three"] += len(hits)
            c["survivor_triples"] += len(set(hits.values()))
            certs = {}
            for g,bits in hits.items():
                if any(g[:i]+(v+1,)+g[i+1:] in hits for i,v in enumerate(g)):
                    continue
                a = x[list(indices(bits))]
                h,ok = classify(a,g)
                c["maximal",h,ok] += 1
                certs.setdefault(bits,[]).append((g,h,ok))
                if not ok:
                    twice = arrays(tuple(2*v for v in d),tuple(2*v for v in mu),
                                   tuple(2*v for v in g))
                    h2 = len(twice)
                    c["uncertified_H2",h,h2] += 1
                    if h2 not in (5,6):
                        lam,nu = boundary(d,g)
                        print("COUNTEREXAMPLE",lam,mu,nu,"gaps",g,"H1=3",
                              a.tolist(),"H2",h2,"doubled arrays",twice,flush=True)
                        return
                    if len(unresolved)<8:
                        unresolved.append((d,mu,g,h,h2))
            for g,bits in hits.items():
                cover = [(h,ok) for m,h,ok in certs[bits]
                         if all(v<=w for v,w in zip(g,m))]
                assert cover
                c["covered",cover[0][0],any(ok for _,ok in cover)] += 1
        if pos%300==0 or pos==len(choices):
            print("through order",pos,"of",len(choices),"seconds",
                  round(monotonic()-start,1),flush=True)
        if monotonic()-start>265:
            break
    print("range of orders (inclusive, one-based)",offset+1,pos,flush=True)
    for mu,c in stats.items():
        print(mu,dict(c),flush=True)
    print("unresolved examples (d,mu,g,base dimension,H2)",unresolved)

run(8,((6,5,2,1),(6,5,3)))
```
