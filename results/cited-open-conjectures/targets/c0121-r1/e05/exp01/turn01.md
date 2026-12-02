```python
from pathlib import Path
from tempfile import mkdtemp
import sys
work = Path(mkdtemp(prefix="ptolemy_circuits_"))
src = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

T7 = ((0,2),(2,4),(4,7),(0,7),(2,7),(4,6),(7,9))
def cross(x,y):
    a,b=x; c,d=y
    return a<c<b<d or c<a<d<b
def diag(m):
    return [(a,b) for a,b in combinations(range(m),2) if 1<b-a<m-1]
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def canon(d): return d if next(t for t in d if t)>0 else tuple(-t for t in d)
def supports(T):
    n=len(T); m=n+3; zero=(0,)*n
    pt={s:{tuple(int(i==j) for i in range(n)):1} for j,s in enumerate(T)}
    for a in range(m): pt[tuple(sorted((a,(a+1)%m)))]={zero:1}
    def get(a,b):
        if a>b: a,b=b,a
        if (a,b) not in pt:
            c,d=next(t for t in T if cross(t,(a,b)))
            div=next(iter(pt[c,d]))
            ans=Counter()
            for A,B in [((a,c),(b,d)),((a,d),(b,c))]:
                for x,cx in get(*A).items():
                    for y,cy in get(*B).items():
                        ans[sub(add(x,y),div)]+=cx*cy
            pt[a,b]=dict(ans)
        return pt[a,b]
    return {s:get(*s) for s in diag(m)}
def integralize(v):
    f=[Fraction(float(x)).limit_denominator(100000) for x in v]
    L=lcm(*(x.denominator for x in f))
    return tuple(int(x*L) for x in f)
def separates(d,rows):
    # Return true/false only after checking an integer certificate.
    if not rows: return True
    n=len(d); R=np.array(rows,dtype=int); D=np.array(d,dtype=int)
    sol=linprog(np.zeros(n),A_eq=D[None,:],b_eq=[0],A_ub=R,b_ub=-np.ones(len(R)),bounds=(None,None),method="highs")
    if sol.success:
        w=integralize(sol.x)
        assert dot(w,d)==0 and all(dot(w,r)<0 for r in rows)
        return True
    assert sol.status==2
    # Farkas: nonzero nonnegative combination of rows belongs to span(d).
    Q=np.block([[R.T,-D[:,None]],[np.ones((1,len(R))),np.zeros((1,1))]])
    sol=linprog(np.zeros(len(R)+1),A_eq=Q,b_eq=[0]*n+[1],
                bounds=[(0,None)]*len(R)+[(None,None)],method="highs")
    assert sol.success
    v=integralize(sol.x)
    assert min(v[:-1])>=0 and sum(v[:-1])>0
    assert all(sum(a*r[i] for a,r in zip(v,rows))==v[-1]*d[i] for i in range(n))
    return False
def edges(P):
    S=sorted(P); sums=Counter(add(x,y) for i,x in enumerate(S) for y in S[i:])
    ans=defaultdict(list)
    for x,y in combinations(S,2):
        if sums[add(x,y)]!=1: continue
        d=sub(y,x)
        if separates(d,[sub(s,x) for s in S if s!=x and s!=y]):
            ans[canon(d)].append((x,y))
    return dict(ans)
'''
(work/"circuits.py").write_text(src)
sys.path.insert(0,str(work))
from circuits import *
P=supports(T7)
E={a:edges(p) for a,p in P.items() if len(p)>1}
ds=sorted(set().union(*(set(e) for e in E.values())))
print("work",work)
print("A7: nonseed arcs, support points, two-point edges, distinct differences:",
      len(E),sum(len(P[a]) for a in E),sum(len(L) for e in E.values() for L in e.values()),len(ds))
print("per arc (arc,support size,edge directions):",[(a,len(P[a]),len(e)) for a,e in E.items()])
print("differences with gcd>1:",[(d,gcd(*d)) for d in ds if gcd(*d)>1])
print("by permitted j: distinct parallel differences, distinct nonparallel off-j projections")
for j in (2,3,4):
    proj=[d[:j]+d[j+1:] for d in ds]
    print(T7[j],[(d,d[j]) for d,r in zip(ds,proj) if not any(r)],
          len({canon(r) for r in proj if any(r)}))
```
