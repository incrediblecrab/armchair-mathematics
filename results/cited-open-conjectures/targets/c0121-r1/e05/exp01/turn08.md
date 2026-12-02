```python
from itertools import combinations
from functools import cache
from collections import Counter, defaultdict
from math import prod
from sympy import Matrix

# Recover one small compatible algebraic g=2 candidate, if present, and
# compute its full Laurent slice rather than just its putative face.
T=((0,2),(2,4),(4,7),(0,7),(2,7),(4,6),(7,9))
m,n=10,7
arcs=[(a,b) for a,b in combinations(range(m),2) if 1<b-a<m-1]
zero=(0,)*n
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
def minus(x,y): return tuple(a-b for a,b in zip(x,y))
def times(k,x): return tuple(k*a for a in x)
@cache
def p(a,b):
    if (a,b) in T: return {tuple(int(e==(a,b)) for e in T):1}
    if b-a in (1,m-1): return {zero:1}
    t=next(t for t in T if cross(t,(a,b))); u,v=t; j=T.index(t)
    out=Counter()
    for c,d in ((u,v),(v,u)):
        for x,cx in p(*sorted((a,c))).items():
            for y,cy in p(*sorted((b,d))).items():
                e=list(plus(x,y)); e[j]-=1
                out[tuple(e)]+=cx*cy
    return out

# Certify each candidate factor edge separately with a verified integer
# exposing weight, without requiring the four weights to agree.
import numpy as np
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
E=defaultdict(list)
for a in arcs:
    S=sorted(p(*a))
    for x,y in combinations(S,2):
        d=minus(y,x); R=[minus(s,x) for s in S if s not in (x,y)]
        if R:
            sol=linprog(np.zeros(n),A_eq=[d],b_eq=[0],A_ub=R,b_ub=[-1]*len(R),bounds=(None,None))
            if not sol.success: continue
            v=[Fraction(float(i)).limit_denominator(10000) for i in sol.x]
            L=lcm(*(t.denominator for t in v)); w=tuple(int(L*t) for t in v)
            assert sum(t*k for t,k in zip(d,w))==0
            assert all(sum(t*k for t,k in zip(r,w))<0 for r in R)
        E[d].append((a,x,y))
assert sum(map(len,E.values()))==169
ds=sorted(E)
pairs=defaultdict(list)
for i,k in combinations(range(len(ds)),2):
    for h in (-1,1):
        for l in (-1,1):
            pairs[plus(times(h,ds[i]),times(l,ds[k]))].append((i,k,h,l))

def choices(ids,L=()):
    if not ids: yield L; return
    for z in E[ds[ids[0]]]:
        if all(z[0]!=q[0] and not cross(z[0],q[0]) for q in L):
            yield from choices(ids[1:],L+(z,))

best=None; hits=Counter(); assigned=Counter()
for j in (2,3,4):
    target=tuple(2*int(i==j) for i in range(n))
    for s,opts in pairs.items():
        others=pairs.get(minus(target,s),())
        for i,k,h,l in opts:
            for a,b,u,v in others:
                if k>=a: continue
                ids=(i,k,a,b); sig=(h,l,u,v)
                if Matrix([ds[t] for t in ids]).rank()!=4: continue
                hits[j]+=1
                for zs in choices(ids):
                    assigned[j]+=1
                    score=(prod(len(p(*z[0])) for z in zs),j,zs,sig)
                    if best is None or score<best: best=score
print("Four-factor squarefree primitive g=2 circuits by axis:",dict(hits))
print("Compatible assignments of individually exposed edges:",dict(assigned))
if best is not None:
    _,j,zs,sig=best
    base=tuple(sum(z[1+(k<0)][i] for z,k in zip(zs,sig)) for i in range(n))
    top=tuple(sum(z[1+(k>0)][i] for z,k in zip(zs,sig)) for i in range(n))
    assert minus(top,base)==tuple(2*int(t==j) for t in range(n))
    full={zero:1}
    for arc,_,_ in zs:
        out=Counter()
        for x,c in full.items():
            for y,b in p(*arc).items(): out[plus(x,y)]+=b*c
        full=out
    row={x[j]:c for x,c in full.items() if x[:j]+x[j+1:]==base[:j]+base[j+1:]}
    print("Smallest product of support sizes; T and axis:",best[0],T,T[j])
    print("Factors, individually exposed endpoint pairs, signed v:",list(zip(zs,sig)))
    print("Apparent endpoints:",base,top)
    print("FULL row:",sorted(row.items()),"other q zero")
    print("Exact factor expansions as exponent:coefficient lists:")
    for arc,_,_ in zs: print(arc,sorted(p(*arc).items()))
```
