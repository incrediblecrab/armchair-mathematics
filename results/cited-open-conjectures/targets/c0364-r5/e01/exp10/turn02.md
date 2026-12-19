```python
from itertools import combinations
from functools import cache, reduce
from math import gcd
import sympy as sp

# Homogenize every constant in the proposed family to b; parameter order b,t,s,v,w.
L = [(1,2,0,0,0),(0,2,0,0,0),(1,1,0,0,0),(0,1,0,0,0),(1,0,0,0,0),(0,0,0,0,0)]
U = [(3,0,8,1,1),(1,0,4,0,0),(0,0,3,0,0),(0,0,2,0,0),(0,0,1,0,0),(0,0,0,0,0)]
N = [(2,2,4,0,0),(1,2,4,0,0),(1,1,3,1,0),(1,1,3,0,0),(1,0,2,0,1),(1,0,2,0,0)]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def prim(v):
    g=reduce(gcd,v,0)
    return tuple(x//g for x in v) if g else tuple(v)
def tau(I):
    return tuple(i-j for j,i in reversed(list(enumerate(I))))
@cache
def horn(n):
    rows=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        T={I:tau(I) for I in S}
        for I in S:
            for J in S:
                for K in S:
                    a,b,c=T[I],T[J],T[K]
                    if sum(a)+sum(b)!=sum(c):
                        continue
                    if all(sum(a[i] for i in X)+sum(b[i] for i in Y)>=sum(c[i] for i in Z)
                           for X,Y,Z in horn(r)):
                        rows.append((I,J,K))
    return rows

units=[tuple(int(i==j) for i in range(5)) for j in range(5)]
domain=[(-1,1,0,0,0),(0,1,1,-1,0),(0,1,1,0,-1)]
forms={x:"domain" for x in units+domain}
for I,J,K in horn(6):
    f=prim([sum(L[i][k] for i in I)+sum(U[i][k] for i in J)-sum(N[i][k] for i in K)
            for k in range(5)])
    if any(v<0 for v in f):
        forms.setdefault(f,tuple(tuple(i+1 for i in S) for S in (I,J,K)))

# Exact double description. Two rays are adjacent if their common active
# inequalities do not vanish on a third ray.
def cut(rays,old,f):
    d={r:dot(f,r) for r in rays}
    pos=[r for r in rays if d[r]>0]
    neg=[r for r in rays if d[r]<0]
    if not neg:
        return rays
    out={r for r in rays if d[r]>=0}
    zero={r:sum(1<<j for j,g in enumerate(old) if dot(g,r)==0) for r in rays}
    for p in pos:
        for q in neg:
            m=zero[p]&zero[q]
            if not any(r!=p and r!=q and zero[r]&m==m for r in rays):
                out.add(prim([d[p]*y-d[q]*x for x,y in zip(p,q)]))
    return sorted(out)
rays=units[:]
old=units[:]
for f in forms:
    if f not in old:
        rays=cut(rays,old,f)
        old.append(f)
assert all(dot(f,r)>=0 for r in rays for f in old)
print("homogeneous feasible parameter cone; coordinates (b,t,s,v,w)")
print("Horn triples",len(horn(6)),"distinct constraints considered",len(forms))
print("facets: (normal, source)")
facets=[]
for f in forms:
    zero=[r for r in rays if dot(f,r)==0]
    if zero and sp.Matrix(zero).rank()==4:
        facets.append(f)
        print(f,forms[f])
print("primitive rays",len(rays))
for r in sorted(rays): print(r)

# Integer points at b=1,s>=1: seek minimal cases under translations
# by feasible integral b=0 parameters. A translation adds an integer hive.
def feasible(x):
    return all(dot(x,f)>=0 for f in facets)
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
dirs=[(0,t,s,v,w) for t in range(13) for s in range(5)
      for v in range(t+s+1) for w in range(t+s+1)
      if t+s and feasible((0,t,s,v,w))]
gens=[]
for x in sorted(dirs,key=lambda x:(sum(x),x)):
    if not any(feasible(sub(x,y)) for y in gens):
        gens.append(x)
print("small indecomposable integral directions",gens)
mins=[]
total=0
for s in range(1,7):
    for t in range(1,23):
        for v in range(t+s+1):
            for w in range(t+s+1):
                x=(1,t,s,v,w)
                if feasible(x):
                    total+=1
                    if not any(s>g[2] and feasible(sub(x,g)) for g in gens):
                        mins.append(x)
print("s>=1: sampled feasible",total,"irreducibles",mins)
```
