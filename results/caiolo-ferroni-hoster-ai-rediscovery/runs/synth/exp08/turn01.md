```python
from pathlib import Path
from tempfile import mkdtemp
import sys
work = Path(mkdtemp(prefix="matroid_f8_"))
src = r'''
from functools import cache
from math import comb
from collections import Counter
import sympy as sp

class Geometry:
    def __init__(self, ranks, upper):
        self.r = tuple(ranks)
        self.up = tuple(tuple(row) for row in upper)  # strict superflats per representative
        self.rank = self.r[-1]
        assert self.r[0] == 0
        assert all(t > i and self.r[t] > self.r[i] and m > 0
                   for i,row in enumerate(self.up) for t,m in row)

@cache
def ga(n,j):
    if j < 0 or j > n: return 0
    if j == 0 or j == n: return 1
    return ga(n-1,j-1) + (2**j)*ga(n-1,j)

@cache
def pg(n):
    return Geometry(range(n+1), [[(j,ga(n-i,j-i)) for j in range(i+1,n+1)] for i in range(n+1)])

@cache
def circuit(m):
    assert m >= 3
    r = m-1
    return Geometry(range(r+1), [[(j,comb(m-i,j-i) if j<r else 1)
                                  for j in range(i+1,r+1)] for i in range(r+1)])

@cache
def disjoint(a,b):
    idx = lambda i,j:i*(b+1)+j
    states = [(i,j) for i in range(a+1) for j in range(b+1)]
    return Geometry([i+j for i,j in states],
                    [[(idx(u,v),ga(a-i,u-i)*ga(b-j,v-j))
                      for u in range(i,a+1) for v in range(j,b+1) if (u,v)!=(i,j)]
                     for i,j in states])

@cache
def skeleton(B,k):
    states = [(u,j) for u in range(1,len(B.r)) for j in range(k+1)]
    idx = lambda u,j:(u-1)*(k+1)+j
    def row(u,j):
        return tuple((idx(v,e),a*ga(k-j,e-j)*(1 << ((B.r[v]-B.r[u])*(k-e))))
                     for v,a in ((u,1),)+B.up[u] if v
                     for e in range(j,k+1) if (v,e)!=(u,j))
    return (tuple(B.r[u]+j for u,j in states),tuple(row(u,j) for u,j in states),
            tuple(row(0,j) for j in range(k+1)))

@cache
def fiber(B,k,D):
    assert B.rank and D.rank<=k
    nr,nu,enter = skeleton(B,k)
    v = len(D.r)
    shift = lambda row:tuple((v+i,m) for i,m in row)
    return Geometry(D.r+nr,[D.up[i]+shift(enter[j]) for i,j in enumerate(D.r)]+[shift(row) for row in nu])

@cache
def difference(h,z):
    assert 0<=z<h
    return fiber(pg(h-z),z,pg(0))

def extend(b,v):
    for w in b: v=min(v,v^w)
    if not v: return b
    return tuple(sorted([min(w,w^v) for w in b]+[v],reverse=True))

def explicit(points):
    import numpy as np
    spaces={()}
    for v in points: spaces.update([extend(b,v) for b in spaces])
    flats = sorted(((len(b),sum(1<<j for j,v in enumerate(points) if extend(b,v)==b))
                    for b in spaces),reverse=True)
    mask=np.array([m for _,m in flats],dtype=np.uint64)
    typ=[]; seen={}; kinds=[]
    for i,(r,m) in enumerate(flats):
        ids=np.flatnonzero((mask[:i]&m)==m).tolist()
        row=tuple(sorted(Counter(typ[t] for t in ids).items()))
        key=(r,row)
        if key not in seen: seen[key]=len(kinds); kinds.append(key)
        typ.append(seen[key])
    n=len(kinds)
    return Geometry([r for r,row in reversed(kinds)],
                    [[(n-1-i,m) for i,m in row] for r,row in reversed(kinds)])

def evalpts(q):
    ans=[]
    for y in range(16):
        a,b,c,d=[(y>>i)&1 for i in range(4)]
        ans.append(1+2*y+32*a*b+64*a*c+128*(a*d if q==0 else b*c))
    return ans

@cache
def seed(q): return explicit(evalpts(q))

# A H* = zeta^{rev,sgn}, with A = (F*)^{-1} from Prop. 4.6.
# For a source of corank d: H_i=(-x)^d - sum m*(-1)^g*[g+1]_x*H_target.
def add_edges(delta,d,src_rank,edges,ranks,vals):
    for t,m in edges:
        g=ranks[t]-src_rank
        w=m if g%2 else -m
        for l,h in enumerate(vals[t]):
            a=w*h
            delta[l]+=a
            delta[l+g+1]-=a

def finish(delta,d):
    p=[]; s=0
    for i in range(d+1):
        s+=delta[i]
        p.append(s)
    if d:
        assert p.pop()==0
        assert p==p[::-1] and p[0]>0
    return tuple(p)

def initial(d):
    v=[0]*(d+2)
    v[d]=(-1)**d
    return v

@cache
def nvpolys(B,k):
    nr,nu,enter=skeleton(B,k); R=B.rank+k
    vals=[None]*len(nr)
    for i in reversed(range(len(nr))):
        d=R-nr[i]; delta=initial(d)
        add_edges(delta,d,nr[i],nu[i],nr,vals)
        vals[i]=finish(delta,d)
    entry=[]
    for j,row in enumerate(enter):
        d=R-j; delta=initial(d)
        add_edges(delta,d,j,row,nr,vals)
        entry.append(tuple(delta))
    return entry

def chow(B,k,D):
    assert D.rank<=k
    entry=nvpolys(B,k); vals=[None]*len(D.r)
    for i in reversed(range(len(D.r))):
        j=D.r[i]; d=B.rank+k-j; delta=list(entry[j])
        add_edges(delta,d,j,D.up[i],D.r,vals)
        vals[i]=finish(delta,d)
    return vals[0]

def gamma(h):
    d=len(h)-1; v=[]
    for i in range(d//2+1):
        v.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(v)))
    assert all(c>0 for c in v)
    return tuple(v)

x=sp.Symbol("x")
def sturm(h):
    p=sp.Poly.from_list(list(reversed(h)),gens=x,domain=sp.ZZ).primitive()[1]
    f=p.sqf_part()
    if not f.degree(): return 0,0,0
    a,b=f,f.diff().primitive()[1]
    sig=[]
    def record(a):
        s=1 if a.LC()>0 else -1
        z=int(sp.sign(a.TC()))
        sig.append((s*(-1)**a.degree(),z,s))
    record(a)
    while not b.is_zero:
        record(b)
        s=-1 if b.LC()>0 or (a.degree()-b.degree()+1)%2==0 else 1
        rem=a.prem(b).primitive()[1]
        a,b=b,rem if s==1 else -rem
    def var(j):
        s=[r[j] for r in sig if r[j]]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return f.degree(),var(0)-var(1),var(1)-var(2)
'''
(work/"f8.py").write_text(src)
sys.path.insert(0,str(work))
from f8 import *
print("module:",work,flush=True)
assert chow(circuit(4),0,pg(0))==(3,11,3)
for m,k in [(3,6),(6,5),(12,4),(12,8),(3,12),(12,12),(13,12)]:
    dec=[("empty",pg(0)),("PG",pg(k)),("split-1",disjoint(1,k-1)),
         ("split-bal",disjoint(k//2,k-k//2)),("affine",difference(k,k-1))]
    if k>=8:
        dec += [("PG8-PG6",difference(8,6))]
        for t in sorted({0,k-8}):
            dec += [(f"eval-{q}+{t}",fiber(seed(q),t,pg(0))) for q in range(2)]
    results=Counter()
    for name,D in dec:
        h=chow(circuit(m),k,D); c=sturm(h)
        results[c]+=1
        if c!=(len(h)-1,len(h)-1,0): print("EXCEPTION",m,k,name,h,c,flush=True)
        if (m,k,name) in [(12,4,"empty"),(3,12,"eval-0+0"),(3,12,"eval-1+0")]:
            print("gamma",m,k,name,gamma(h),flush=True)
    print("circuit length, kernel dim, (sqf degree, negative, positive):",m,k,dict(results),flush=True)
for q in range(2):
    B=seed(q)
    print("seed",q,"rank",B.rank,"upper types",len(B.r),"rank counts",
          sorted(Counter({r:sum(m for t,m in B.up[0] if B.r[t]==r)
                          for r in range(1,B.rank+1)}).items()),flush=True)
    for k in (4,8,12):
        pol=[chow(B,k,pg(a)) for a in range(k+1)]
        print("swapped",q,k,dict(Counter(sturm(p) for p in pol)),flush=True)
```

