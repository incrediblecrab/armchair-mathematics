```python
from itertools import accumulate, combinations_with_replacement
from functools import lru_cache, cache
from collections import Counter
from fractions import Fraction
from math import lcm, comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

start = monotonic()

@lru_cache(maxsize=24000)
def strips(sh,k,total,old,top):
    n = len(sh)
    cap = [0 if r<k else min(total if r==0 else sh[r-1]-sh[r],
                              total if top is None else top[r]-sh[r])
           for r in range(n)]
    tail = [sum(cap[r:]) for r in range(n+1)]
    above = (0,*accumulate(old))
    out = []
    def visit(r,left,q):
        if left==0:
            q += (0,)*(n-r)
            out.append((tuple(a+b for a,b in zip(sh,q)),q))
            return
        if r==n or tail[r]<left:
            return
        hi = min(left,cap[r])
        if k:
            hi = min(hi,above[r]-(total-left))
        for z in range(max(0,left-tail[r+1]),hi+1):
            visit(r+1,left-z,q+(z,))
    visit(0,total,())
    return out

def paths(l,m,top=None):
    n = len(l)
    end = sum(x>0 for x in m)
    def visit(k,sh,old,path):
        if top is not None and any(sh[r]<top[r+end-k] for r in range(n-end+k)):
            return
        if k==end:
            if top is None or sh==top:
                yield path
        else:
            for new,q in strips(sh,k,m[k],old,top):
                yield from visit(k+1,new,q,path+(new,))
    yield from visit(0,l,(0,)*n,(l,))

def interior(path):
    n = len(path[0])
    return tuple(sum(path[min(i,len(path)-1)][:j])
                 for j in range(2,n) for i in range(1,j))

def slacks(t,x):
    n = len(t[0])
    L,U,V = [(0,*accumulate(a)) for a in t]
    H = {(0,j):L[j] for j in range(n+1)}
    H.update({(j,j):V[j] for j in range(n+1)})
    H.update({(i,n):L[n]+U[i] for i in range(n+1)})
    H.update(zip(((i,j) for j in range(2,n) for i in range(1,j)),x))
    s = []
    for j in range(2,n+1):
        for i in range(1,j):
            s.extend((H[i,j]-H[i-1,j]-H[i,j-1]+H[i-1,j-1],
                      H[i-1,j-1]-H[i-1,j-2]-H[i,j]+H[i,j-1],
                      H[i,j-1]-H[i-1,j-1]-H[i+1,j]+H[i,j]))
    return np.array(s,dtype=int)

# Give an explicit fourth-hive displacement for every minimal excluded
# direction of the prescribed permutation, and count its entire base fiber.
seed = ((3,2,1,0,0,0),(2,1,1,0,0,0),(4,3,2,1,0,0))
pi = (2,4,0,5,1,3)
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
P = sorted(interior(p) for p in paths(*seed))
for k in range(2,6):
    b = tuple(int(i<k) for i in range(6))
    w = tuple(b[i] for i in pi)
    a = tuple(sum(max(0,w[j+1]-w[j]) for j in range(i,5)) for i in range(6))
    gen = (a,b,add(a,w))
    g, = (interior(p) for p in paths(*gen))
    t = tuple(add(i,j) for i,j in zip(seed,gen))
    pts = sorted(interior(p) for p in paths(*t))
    translated = [add(p,g) for p in P]
    extra = next(x for x in pts if x not in translated)
    assert min(slacks(t,extra))>=0
    print("column height",k,"base coefficient",len(pts),
          "fourth hive minus translated first seed hive",
          tuple(x-y for x,y in zip(extra,translated[0])),flush=True)

# Reuse the rational-hull test at rank eight. Require nu_8>0 so this
# search does not just pad the previously tested rank-six outputs.
n = 8
zero = (0,)*n
D = (n-1)*(n-2)//2
E = np.eye(D,dtype=int)
A = -np.array([slacks((zero,zero,zero),e) for e in E]).T

def rationalize(v):
    f = [Fraction(float(x)).limit_denominator(10**6) for x in v]
    den = lcm(*(x.denominator for x in f))
    return np.array([x.numerator*(den//x.denominator) for x in f],dtype=object),den

@lru_cache(None)
def plane(rows):
    C = A[list(rows)]
    T = C.copy()%101
    rank = 0
    for j in range(D):
        hits = np.flatnonzero(T[rank:,j])
        if len(hits):
            i = rank+int(hits[0])
            T[[i,rank]] = T[[rank,i]]
            inv = pow(int(T[rank,j]),-1,101)
            T[rank+1:] = (T[rank+1:] -
                          (T[rank+1:,j:j+1]*inv%101)*T[rank])%101
            rank += 1
    if rank!=D-2:
        return False
    lp = linprog(np.ones(len(C)),A_eq=C.T,b_eq=np.zeros(D),
                 bounds=(1,None),method="highs")
    if not lp.success:
        return False
    y,den = rationalize(lp.x)
    return min(y)>0 and all(y@C==0)

def separation(P,s,minor):
    v,w = P[1:]-P[0]
    j,k = np.argwhere(minor!=0)[0]
    det = int(minor[j,k])
    u = (w[k]*E[j]-w[j]*E[k])*int(np.sign(det))
    t = (v[j]*E[k]-v[k]*E[j])*int(np.sign(det))
    cuts = [(-u,0),(-t,0),(u+t,abs(det))]
    for i in range(D):
        if i not in (j,k):
            f = abs(det)*E[i]-v[i]*u-w[i]*t
            cuts.extend([(f,0),(-f,0)])
    for c,h in cuts:
        lp = linprog(-c,A_ub=A,b_ub=s,bounds=(None,None),method="highs")
        assert lp.success
        z,q = rationalize(lp.x)
        if c@z>q*h and all(A@z<=q*s):
            return q,tuple(q*P[0].astype(object)+z)
        y,b = rationalize(-lp.ineqlin.marginals)
        assert min(y)>=0 and all(y@A==b*c) and y@s<=b*h
    return None

parts = [tuple(reversed(p))+(0,) for p in
         combinations_with_replacement(range(4),n-1)]
for stage in ("at least one width <= 2","both widths exactly 3"):
    stats = Counter()
    pairs = [(l,m) for l in parts for m in parts
             if ((min(l[0],m[0])<=2)==(stage=="at least one width <= 2"))
             and sum(x>0 for x in l+m)>=n]
    for l,m in pairs:
        if monotonic()-start>253:
            break
        fibers = {}
        for path in paths(l,m):
            nu = path[-1]
            if not nu[-1]:
                continue
            if nu not in fibers:
                fibers[nu] = [path]
            elif fibers[nu] is not None:
                if len(fibers[nu])==3:
                    fibers[nu] = None
                else:
                    fibers[nu].append(path)
        stats["positive triples"] += len(fibers)
        for nu,ps in fibers.items():
            if ps is None or len(ps)!=3:
                continue
            P = np.array([interior(p) for p in ps])
            v,w = P[1:]-P[0]
            minor = np.outer(v,w)-np.outer(w,v)
            if not np.any(minor):
                stats["collinear (not tested)"] += 1
                continue
            assert np.gcd.reduce(np.abs(minor.ravel()))==1
            s = slacks((l,m,nu),P[0])
            S = s-(P-P[0])@A.T
            assert S.min()>=0
            rows = tuple(np.flatnonzero(np.all(S==0,axis=0)).tolist())
            edges = all(np.any((S[i]>0)&(S[(i+1)%3]==0)&(S[(i+2)%3]==0))
                        for i in range(3))
            if not (edges and plane(rows)):
                result = separation(P,s,minor)
                if result is not None:
                    q,hive = result
                    scaled = tuple(tuple(q*x for x in part) for part in (l,m,nu))
                    assert min(slacks(scaled,hive))>=0
                    count = sum(1 for _ in paths(*scaled))
                    assert count>comb(q+2,2)
                    print("COUNTEREXAMPLE:",(l,m,nu),"base hives",P.tolist(),
                          "scale",q,"outside integral hive",hive,
                          "exact coefficient",count,"predictions",2*q+1,comb(q+2,2))
                    raise SystemExit
                stats["used full dual separation"] += 1
            stats["certified triangular for every M"] += 1
        stats["completed input pairs"] += 1
    print("Rank 8,",stage,"eligible pairs",len(pairs),dict(stats),
          "exhaustive",stats["completed input pairs"]==len(pairs),flush=True)
    if stats["completed input pairs"]<len(pairs):
        break
```
