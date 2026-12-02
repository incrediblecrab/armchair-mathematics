```python
from fractions import Fraction
from itertools import product
from math import comb, factorial, lcm
from time import monotonic
import numpy as np

base = (23,20,19,15,14,13,9,8,7,3,2,1)
inner = (14,13,12,11,10,9,8)
params = list(product(range(3),range(4),range(4),range(4)))
ends = []
for p in params:
    b = list(base)
    for i,d in zip((1,3,6,9),p):
        b[i] += d
    ends.append(tuple(b))
upper = ends[-1]
def mask(a):
    return sum(1 << (x-1) for x in a if x)

pop = np.array([x.bit_count() for x in range(4096)],dtype=np.int16)
wt = np.array([sum(j+1 for j in range(12) if x >> j & 1)
               for x in range(4096)],dtype=np.int16)
D = lcm(*range(1,76))
F = factorial(75)
weights = [[] for _ in range(76)]
f = [1]
for k in range(1,76):
    f = [a-(k-1)*b for a,b in zip([0]+f,f+[0])]
    for j in range(1,k+1):
        weights[j].append(f[j]*(F//factorial(k)))

def chains(mu):
    M = sum(upper)-sum(mu)
    a = np.array([0],dtype=np.int32)
    for lo,hi in reversed(list(zip(mu,upper))):
        blocks = [] if lo else [a[:1]]
        for x in range(max(1,lo),hi+1):
            b = 1 << (x-1)
            blocks.append(a[:a.searchsorted(b)]+b)
        a = np.concatenate(blocks)
    del blocks
    rank = wt[a & 4095]+wt[a >> 12]+12*pop[a >> 12]-sum(mu)
    order = np.argsort(rank,kind="stable")
    a,rank = a[order],rank[order]
    cuts = rank.searchsorted(np.arange(M+2))
    n = len(a)
    loc = np.full(int(a.max())+1,-1,dtype=np.int32)
    loc[a] = np.arange(n,dtype=np.int32)
    ep = loc[[mask(b) for b in ends]]
    assert min(ep) >= 0 and a[0] == mask(mu) and ep[-1] == n-1
    del rank,order
    edges = []
    for q in range(upper[0]):
        bit = 1 << max(0,q-1)
        test = (a & (3*bit)) == bit if q else (a & 1) == 0
        u = np.flatnonzero(test).astype(np.int32)
        nxt = a[u]+bit
        ok = nxt < len(loc)
        u,z = u[ok],loc[nxt[ok]]
        ok = z >= 0
        u,z = u[ok],z[ok]
        h = a[u] >> q
        ri = pop[h & 4095]+pop[h >> 12]
        for i in range(len(upper)):
            if mu[i] <= q < upper[i]:
                take = ri == i
                uu,zz = u[take],z[take]
                if len(uu):
                    edges.append((i,q,uu,zz,uu.searchsorted(cuts)))
    edges.sort(key=lambda e:e[:2])
    del a,loc,u,z,nxt,h,ri,test,ok,take
    v = np.ones(n,dtype=object)
    v[0] = 0
    data = [[0]*len(ends),v[ep].tolist()]
    for k in range(2,M+1):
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
    assert data[2][-1] == n-2
    return n,list(zip(*data))

def signs(ds):
    return (sum(x<0 for x in ds),sum(x==0 for x in ds),sum(x>0 for x in ds))

def analyze(s):
    mu = tuple(x-int(i >= 7-s) for i,x in enumerate(inner))+(0,)*5
    n,vectors = chains(mu)
    linear,gaps = {},{}
    zeros = total = 0
    for p,lam,c in zip(params,ends,vectors):
        m = sum(lam)-sum(mu)
        assert c[m] > 0 and c[1] == 1 and not any(c[m+1:])
        c = c[:m+1]
        S = sum((1 if k%2 else -1)*(D//k)*c[k] for k in range(1,m+1))
        ell = linear[p] = Fraction(S,D)
        for j in range(1,m+1):
            num = sum(x*y for x,y in zip(c[j:],weights[j]))
            if j == 1:
                assert num*D == S*F
            if num < 0:
                print("NEGATIVE","lambda",lam,"mu",mu[:7],"degree",j,
                      "coefficient",Fraction(num,F),"c_0,...,c_m",c,flush=True)
                return None
            zeros += (num == 0)
        total += m
        A = [sum((-1)**(d+1-k)*comb(m-k,d+1-k)*c[k]
                 for k in range(1,d+2)) for d in range(m)]
        assert min(A) >= 0 and sum(A) == c[m]
        E = sum(A[d]*factorial(d)*factorial(m-1-d) for d in range(0,m,2))
        O = sum(A[d]*factorial(d)*factorial(m-1-d) for d in range(1,m,2))
        assert Fraction(E-O,factorial(m)) == ell
        gaps[p] = Fraction(E-O,E)
    lo,hi,close = min(params,key=linear.get),max(params,key=linear.get),min(params,key=gaps.get)
    moves = [signs([linear[q]-v for p,v in linear.items()
                    if (q := p[:i]+(p[i]+1,)+p[i+1:]) in linear]) for i in range(4)]
    print("suffix",s,"ideals",n,"degrees_checked",total,"zero",zeros,
          "min",lo,str(linear[lo]),"max",hi,str(linear[hi]),
          "closest_descent_gap",close,str(gaps[close]),"its_linear",str(linear[close]),
          "distinct_linear",len(set(linear.values())),"outer_moves_(-,0,+)",moves,
          "largest_endpoint_c_m",vectors[-1][-1],flush=True)
    return linear

start = monotonic()
previous = None
for s in (5,6,7):
    tick = monotonic()
    linear = analyze(s)
    if linear is None:
        break
    if previous is not None:
        print("suffix_move",s-1,s,"(-,0,+)",
              signs([linear[p]-previous[p] for p in params]),flush=True)
    previous = linear
    elapsed = monotonic()-tick
    print("seconds",round(elapsed,2),flush=True)
    if s < 7 and monotonic()-start + 1.15*elapsed > 277:
        print("next_suffix",s+1,flush=True)
        break
```
