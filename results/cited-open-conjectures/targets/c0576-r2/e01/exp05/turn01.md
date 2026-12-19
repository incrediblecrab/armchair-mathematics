```python
from itertools import combinations, permutations, product
from fractions import Fraction
from math import comb
import numpy as np
from scipy.optimize import linprog

E = 127
def mask(s):
    return sum(1 << (int(i)-1) for i in s)
T = list(map(mask, ("123","145","167","246","257","347","356")))
U = [E ^ t for t in T]
pts = [1 << i for i in range(7)]
lines = [i|j for i,j in combinations(pts,2)]
planes = T+U
flats = [0]+pts+lines+planes+[E]
sub = lambda x,y: (x & y) == x
bases = [E^x for x in range(128) if x.bit_count()==3 and x not in T]
rank = [max((x & B).bit_count() for B in bases) for x in range(128)]
assert set(flats)=={x for x in range(128) if all(rank[x|p]>rank[x] for p in pts if not p&x)}
LP = [[i for i,P in enumerate(planes) if sub(l,P)] for l in lines]
assert all(len(u)==3 for u in LP)

def witness(a,cs,b):
    # A flag splits into consecutive intervals. The element weights on an
    # interval sum to h(B)-h(A) and dominate h(G)-h(A) on every intermediate G.
    h = dict(zip(flats,[0]+[0]*7+list(map(int,cs))+list(map(int,b))+[int(a)]))
    biggest_den = 1
    for A,B in product(flats,repeat=2):
        if A==B or not sub(A,B): continue
        p = [i for i in pts if i & (B^A)]
        mid = [G for G in flats if A!=G!=B and sub(A,G) and sub(G,B)]
        if not mid: continue
        m = [[int(bool(i&G)) for i in p] for G in mid]
        rhs = [h[G]-h[A] for G in mid]
        sol = linprog(np.zeros(len(p)), A_ub=-np.array(m),b_ub=-np.array(rhs),
                      A_eq=[np.ones(len(p))],b_eq=[h[B]-h[A]],
                      bounds=(None,None),method="highs")
        if not sol.success: return ("not certified",A,B)
        w = [Fraction(float(t)).limit_denominator(10000) for t in sol.x]
        assert sum(w)==h[B]-h[A] and all(sum(x*y for x,y in zip(row,w))>=v for row,v in zip(m,rhs))
        biggest_den=max(biggest_den,max(x.denominator for x in w))
    return ("exact nef",biggest_den)

def invariants(a,cs,b):
    V=a**3-sum(int(x)**3 for x in b)
    Q=comb(a-1,3)-sum(comb(int(x),3) for x in b)
    for c,pp in zip(cs,LP):
        c=int(c); d=a-sum(int(b[j]) for j in pp)
        V-=3*c*c*d+4*c**3
        Q-=comb(c,2)*(d+3)+4*comb(c,3)
    return V,Q

print("seed",invariants(9,[1]*21,[3]*7+[4]*7),witness(9,[1]*21,[3]*7+[4]*7))
aut=[]
for perm in permutations(pts):
    images=[sum(perm[i] for i,p in enumerate(pts) if p&t) for t in T]
    if set(images)==set(T): aut.append([T.index(x) for x in images])
aut=np.array(aut)
assert len(aut)==168
priority=np.unique(np.sort(aut[:,[0,1,3,2]],axis=1),axis=0)
incT=np.array([[int(bool(t&p)) for p in pts] for t in T])
incU=1-incT
li=[(t,j-7,k-7) for t,j,k in LP]

def search(a,s):
    # Enumerate a necessary-inequality superset of every nef tuple with
    # constant pair weight s. Each of the fourteen plane weights is free.
    n=a-6*s
    dt=np.array(list(product(range(n+1),repeat=7)),dtype=np.int64)
    t=dt+2*s; u=dt+3*s
    t=t[np.all(t@incT<=a,axis=1)]
    u=u[np.all(u@incU<=2*a,axis=1)]
    st=t.sum(axis=1); ct=(t*(t-1)*(t-2)//6).sum(axis=1); vt=(t**3).sum(axis=1)
    prized=np.max(t[:,priority].sum(axis=2),axis=1)>a+2*s
    seen=set(); cnt=[0,0]; neg=[0,0]; best=[None,None]
    for v in u:
        key=tuple(v)
        if key in seen: continue
        orbit=set(map(tuple,v[aut])); seen.update(orbit)
        cap=a-v
        for i,j,k in li: cap[i]=min(cap[i],a+2*s-v[j]-v[k])
        ok=np.all(t<=cap,axis=1)
        if not np.any(ok): continue
        ds=21*a-3*st-6*v.sum()
        V=a**3-vt-(v**3).sum()-3*s*s*ds-84*s**3
        Q=comb(a-1,3)-ct-(v*(v-1)*(v-2)//6).sum()-comb(s,2)*(ds+63)-84*comb(s,3)
        ok &= V>0
        for j,good in enumerate((ok,ok&prized)):
            ids=np.flatnonzero(good)
            if not len(ids): continue
            cnt[j]+=len(ids)*len(orbit); neg[j]+=int(np.sum(Q[ids]<0))*len(orbit)
            k=ids[np.argmin(Q[ids])]
            entry=(int(Q[k]),int(V[k]),tuple(map(int,t[k])),tuple(map(int,v)))
            if best[j] is None or entry<best[j]: best[j]=entry
    print("a,s",a,s,"outer big counts (all, priority up to relabeling)",cnt,
          "negative",neg,"minima",best,flush=True)
    for entry in dict.fromkeys(best):
        if entry:
            q,V,tt,uu=entry
            assert invariants(a,[s]*21,tt+uu)==(V,q)
            print("  minimizer:",witness(a,[s]*21,tt+uu),flush=True)

for s in (1,2):
    for n in range(5):
        search(6*s+n,s)
```
