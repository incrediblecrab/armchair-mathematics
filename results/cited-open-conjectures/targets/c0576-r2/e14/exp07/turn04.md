```python
from itertools import combinations, product
from math import comb, gcd, lcm
from fractions import Fraction
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def run(S,a):
    # At b=2 and a=6,7 every nef line height is binary:
    # cross-lines lie in odd planes of height 1; at each active point the
    # two even planes use 6 units off that point, missing its mate and the
    # inactive leg. At the empty interval the four even planes use 12 units
    # with multiplicity 2 on active points and 0 on inactive points.
    b=2; E=255; pts=[1<<i for i in range(8)]; legs=[3,12,48,192]
    L=[sum(t) for t in combinations(pts,2)]
    quads=[x+y for x,y in combinations(legs,2) if x+y!=240]
    sub=lambda f,h:f&h==f
    H=sorted(quads+[sum(t) for t in combinations(pts,3) if not any(sub(sum(t),h) for h in quads)])
    T={sum(1<<(2*i+j) for i,j in zip(S,t)):b+1-2*(sum(t)%2) for t in product((0,1),repeat=3)}
    F=[0]+pts+L+H+[E]; pool=IDPool(); s=Solver(name='cadical195')
    lit={}; const={0:0,E:a,**dict.fromkeys(pts,0),**T}
    for f in L+H:
        if f in const: continue
        ub=(1 if any(sub(f,h) for h in T) else a-6) if f in L else a-3
        lit[f]=[pool.id((f,i)) for i in range(1,ub+1)]
        for u,v in zip(lit[f],lit[f][1:]):s.add_clause([-v,u])
    def atmost(ls,r,guard=[]):
        if r<0:s.add_clause(guard)
        elif len(ls)>r:
            for cl in CardEnc.atmost(ls,r,vpool=pool,encoding=EncType.totalizer).clauses:s.add_clause(guard+cl)
    def cut(terms,r,guard=[]):
        ls=[]
        for f,k in terms.items():
            if f in const:r-=k*const[f];continue
            if k<0:r-=k*len(lit[f])
            ls.extend(([x if k>0 else -x for x in lit[f]])*abs(k))
        atmost(ls,r,guard)
    for l in L:
        hs=[h for h in H if sub(l,h)]
        cut({**dict.fromkeys(hs,1),l:1-len(hs)},a)
    for h in H:
        for p in pts:
            if sub(p,h):cut({**{l:1 for l in L if sub(p,l) and sub(l,h)},h:-1},0)
    # Exact disjoint cuts with traded planes plus any one other plane.
    for A in [0]+pts:
        ts=[h for h in T if sub(A,h)]
        for h in H:
            if not sub(A,h) or h in T:continue
            for k in (1,2,3):
                for t in combinations(ts,k):
                    u=(h,)+t
                    if all((x&y)==A for x,y in combinations(u,2)):cut(dict.fromkeys(u,1),a)
    # For binary c, every line term in Q vanishes. Search Q<0, then Q=0.
    loss0=sum(comb(t,3) for t in T.values()); loss=[]
    for h in H:
        if h not in T:
            for j,x in enumerate(lit[h],1):loss.extend([x]*comb(j-1,2))
    iv=[]
    for B in H+[E]:
        for A in ([0]+pts if B==E else [0]):
            if not sub(A,B):continue
            G=[g for g in L+H if g!=B and sub(A,g) and sub(g,B)]
            if G:
                at=[p for p in pts if sub(p,B^A)]
                mat=np.array([[int(sub(p,g)) for p in at] for g in G])
                iv.append((A,B,G,mat))
    start=monotonic(); added=Counter()
    for target in (-1,0):
        req=comb(a-1,3)-target-loss0; gate=pool.id()
        atmost([-x for x in loss],len(loss)-req,[-gate])
        while monotonic()-start<52:
            if not s.solve(assumptions=[gate]):
                print(S,a,"Q <=",target,"UNSAT; rational packing cuts",dict(added),flush=True);break
            truth=set(s.get_model());z={**const,**{f:sum(x in truth for x in ls) for f,ls in lit.items()}}
            nc=0
            for A,B,G,mat in iv:
                dem=np.array([z[g]-z[A] for g in G])
                res=linprog(-dem,A_ub=mat.T,b_ub=np.ones(mat.shape[1]),bounds=(0,None),method='highs')
                assert res.success
                if -res.fun <= z[B]-z[A]+1e-7:continue
                yf=[Fraction(float(v)).limit_denominator(10000) for v in res.x]
                m=lcm(*(x.denominator for x in yf)); y=[int(x*m) for x in yf]
                assert min(y)>=0 and all(sum(t*int(row[j]) for t,row in zip(y,mat))<=m for j in range(mat.shape[1]))
                assert sum(t*int(v) for t,v in zip(y,dem))>m*(z[B]-z[A])
                terms=Counter({g:t for g,t in zip(G,y) if t});terms[A]+=m-sum(y);terms[B]-=m
                cut(terms,0);added[(A.bit_count(),B.bit_count())]+=1;nc+=1
            if not nc:
                V=a**3-sum(z[h]**3 for h in H)
                for l in L:
                    hs=[h for h in H if sub(l,h)]
                    V-=3*(a-sum(z[h] for h in hs))*z[l]**2+2*(len(hs)-1)*z[l]**3
                Q=comb(a-1,3)-sum(comb(z[h],3) for h in H)
                print(S,a,"interval-surviving candidate V,Q",V,Q,"heights",[(f,z[f]) for f in L+H if z[f]],flush=True)
                s.delete();return
        else:
            print(S,a,"unresolved at",target,"cuts",dict(added),flush=True);s.delete();return
        s.add_clause([-gate])
    s.delete()
for a in (6,7):
    for S in [(0,1,2),(0,2,3)]:run(S,a)
```
