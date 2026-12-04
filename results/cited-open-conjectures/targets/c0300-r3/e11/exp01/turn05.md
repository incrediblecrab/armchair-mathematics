```python
import itertools as it
import math
from fractions import Fraction as F
from functools import reduce
from collections import defaultdict
import numpy as np
import sympy as sp
from scipy.optimize import linprog

masks = [x for x in range(256) if x.bit_count() == 3]
def counts(t):
    x,y,z=t
    return ((x&y).bit_count(), (x&z).bit_count(), (y&z).bit_count(), (x&y&z).bit_count())
R={}
for y,z in it.product(masks,repeat=2):
    t=(7,y,z)
    R.setdefault(counts(t),t)
points=sorted(R)
reps={
    3: ((24,20,10,5,3),(4,0,1)),
    176: ((24,20,10,5,3),(1,2,0)),
    16985522176: ((32,48,40,20,10,7),(1,2,0)),
    6848503856: ((160,96,144,80,12,3,138,69),(1,2,0)),
    223207440384: ((1536,1280,768,144,72,1216,560,296,134,69,35),(2,0,1)),
    4: ((2,1),(1,0,0)),
    141734051840: ((4,4,3),(1,0,0)),
    137438953472: ((0,),(0,0,0)),
}
D=[0]*7
for i,j in [(0,4),(1,4),(0,5),(1,5),(0,2),(2,3),(3,1),(5,6)]:
    D[i]|=1<<j
    D[j]|=1<<i
reps[131076]=(tuple(D),(4,6,6))

def primitive(row):
    r=list(map(F,row))
    den=math.lcm(*(x.denominator for x in r))
    v=tuple(int(x*den) for x in r)
    g=reduce(math.gcd,v)
    assert g>0
    return tuple(x//g for x in v)

def det(A):
    if not A: return 1
    if len(A)==1: return A[0][0]
    if len(A)==2: return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    (a,b,c),(d,e,f),(g,h,i)=A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def hull(V):
    # Return exact affine-hull equations (as paired inequalities) and facets.
    V=sorted(set(V))
    p=V[0]
    A=sp.Matrix([[a-b for a,b in zip(v,p)] for v in V])
    piv=A.rref()[1]
    d=len(piv)
    H=set()
    for q in A.nullspace():
        u=primitive([*q,sum(q[j]*p[j] for j in range(4))])
        H.update((u,tuple(-s for s in u)))
    faces=set()
    for vs in it.combinations(V,d) if d else ():
        z=vs[0]
        M=[[v[j]-z[j] for j in piv] for v in vs[1:]]
        c=[(-1)**k*det([row[:k]+row[k+1:] for row in M]) for k in range(d)]
        if not any(c): continue
        cv=lambda v: sum(x*v[j] for x,j in zip(c,piv))
        b=cv(z)
        lo,hi=min(map(cv,V)),max(map(cv,V))
        if lo<b<hi: continue
        s=1 if hi==b else -1
        u=[0]*4
        for j,x in zip(piv,c): u[j]=s*x
        faces.add(primitive(u+[s*b]))
    return d,H,faces

def oracle(a,t):
    n=len(a)
    sets=[s for s in range(1<<n) if all(not(s>>i&1 and s&a[i]) for i in range(n))]
    A=np.array([[1]+[(s>>i)&1 for i in range(n)] for s in sets],dtype=int).T
    tr=np.array([[int(all(s>>t[j]&1 for j in J)) for J in ((0,1),(0,2),(1,2),(0,1,2))]
                 for s in sets],dtype=int)
    rhs=np.array([8]+[3]*n,dtype=int)
    cached={}
    def opt(c):
        if c in cached: return cached[c]
        obj=tr@np.array(c,dtype=int)
        lp=linprog(-obj,A_eq=A,b_eq=rhs,method="highs-ds")
        assert lp.success,lp.message
        x={k:F(float(v)).limit_denominator(10**6) for k,v in enumerate(lp.x) if v>1e-10}
        y=[F(-float(v)).limit_denominator(10**6) for v in lp.eqlin.marginals]
        assert all(w>=0 for w in x.values())
        assert all(sum(x[k]*int(ai[k]) for k in x)==int(bi) for ai,bi in zip(A,rhs))
        assert all(sum(y[i] for i,h in enumerate(col) if h)>=int(o) for col,o in zip(A.T,obj))
        p=tuple(sum(w*int(tr[k,j]) for k,w in x.items()) for j in range(4))
        h=sum(v*q for v,q in zip(p,c))
        assert h==sum(w*int(b) for w,b in zip(y,rhs))
        cached[c]=(h,p)
        return h,p
    return opt

perms=list(it.permutations(range(3)))
trans=[[points.index(counts(tuple(R[p][j] for j in g))) for p in points] for g in perms]
def image(b,row):
    return sum(1<<j for i,j in enumerate(row) if b>>i&1)
def pattern(t):
    return tuple(t[i]==t[j] for i,j in ((0,1),(0,2),(1,2)))
polys={}
all_equal=True
for b,(a,t) in reps.items():
    V={p for i,p in enumerate(points) if b>>i&1}
    initial=set(V)
    opt=oracle(a,t)
    while True:
        d,E,H=hull(V)
        extra=set()
        for row in sorted(E|H):
            h,p=opt(row[:4])
            if h>row[4]: extra.add(p)
        if not extra: break
        assert not extra&V
        V.update(extra)
    print("representative",b,"dimension",d,"affine codimension",len(E)//2,"facets",len(H),
          "8-sample hull exact",V==initial,
          "extra support points",[tuple(str(x) for x in p) for p in sorted(V-initial)],flush=True)
    all_equal &= V==initial
    if b==131076: continue
    for g,rr in zip(perms,trans):
        def perm_point(p):
            k={(0,1):p[0],(0,2):p[1],(1,2):p[2]}
            return tuple(k[tuple(sorted((g[i],g[j])))] for i,j in ((0,1),(0,2),(1,2)))+(p[3],)
        W={perm_point(p) for p in V}
        _,ee,hh=hull(W)
        key=image(b,rr)
        polys[key]=(W,ee|hh,pattern(tuple(t[i] for i in g)))
assert len(polys)==25
def contained(b,c):
    return all(sum(v*q for v,q in zip(p,row))<=row[4]
               for p in polys[b][0] for row in polys[c][1])
minimal=defaultdict(list)
for b,(_,_,pat) in sorted(polys.items()):
    if not any(c!=b and polys[c][2]==pat and contained(c,b) and not contained(b,c) for c in polys):
        minimal[pat].append(b)
print("all discrete minimal representatives equal their continuous hulls:",all_equal)
print("inclusion-minimal among the 25 continuous representative polytopes:",dict(minimal))

def extend(a,t,fixed):
    dom=[set(masks) for _ in a]
    for v,m in zip(t,fixed): dom[v]&={m}
    def solve(ds):
        if any(not s for s in ds): return None
        candidates=[(len(s),i) for i,s in enumerate(ds) if len(s)>1]
        if not candidates:
            z=tuple(next(iter(s)) for s in ds)
            return z if all(not(z[i]&z[j]) for i in range(len(a)) for j in range(i) if a[i]>>j&1) else None
        _,i=min(candidates)
        for x in sorted(ds[i]):
            nd=[s.copy() for s in ds]; nd[i]={x}
            for j in range(len(a)):
                if a[i]>>j&1: nd[j]={y for y in nd[j] if not x&y}
            z=solve(nd)
            if z is not None: return z
        return None
    z=solve(dom)
    assert z is not None and tuple(z[i] for i in t)==fixed
    return z
for p in [(7,56,56),(7,25,25)]:
    print("D' vertex masks at 0,...,6 for port masks",p,":",extend(D,(4,6,6),p))
```
