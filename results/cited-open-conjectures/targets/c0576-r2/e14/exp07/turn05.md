```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction as Fr
from math import comb, factorial, lcm, prod
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def experiment(S,a):
    b=2; E=255; P=[1<<i for i in range(8)]; L=[sum(t) for t in combinations(P,2)]
    quads=[15,51,195,60,204]; sub=lambda x,y:x&y==x
    H=sorted(quads+[sum(t) for t in combinations(P,3) if not any(sub(sum(t),h) for h in quads)])
    T={sum(1<<(2*i+j) for i,j in zip(S,t)):b+1-2*(sum(t)%2) for t in product((0,1),repeat=3)}
    F=[0]+P+L+H+[E]; rank=[next(r for r,fs in enumerate(([0],P,L,H,[E])) if any(sub(x,f) for f in fs)) for x in range(256)]
    const={0:0,E:a,**dict.fromkeys(P,0),**T}; pool=IDPool(); s=Solver(name="cadical195")
    lit={}
    for f in L+H:
        if f in const:continue
        cap=(1 if any(sub(f,h) for h in T) else a-6) if f in L else a-3
        lit[f]=[pool.id((f,j)) for j in range(1,cap+1)]
        for x,y in zip(lit[f],lit[f][1:]):s.add_clause([-y,x])
    def atmost(ls,r,guard=()):
        if r<0:s.add_clause(list(guard))
        elif len(ls)>r:
            for cl in CardEnc.atmost(ls,r,vpool=pool,encoding=EncType.totalizer).clauses:s.add_clause(list(guard)+cl)
    def cut(terms,r):
        ls=[]
        for f,k in terms.items():
            if f in const:r-=k*const[f];continue
            if k<0:r-=k*len(lit[f])
            ls.extend(([x if k>0 else -x for x in lit[f]])*abs(k))
        atmost(ls,r)
    for l in L:
        hs=[h for h in H if sub(l,h)]
        cut({**dict.fromkeys(hs,1),l:1-len(hs)},a)
    for h in H:
        for p in P:
            if sub(p,h):cut({**{l:1 for l in L if sub(p,l) and sub(l,h)},h:-1},0)
    for A in [0]+P:
        ts=[h for h in T if sub(A,h)]
        for h in H:
            if sub(A,h) and h not in T:
                for k in (1,2,3):
                    for tt in combinations(ts,k):
                        if all(x&y==A for x,y in combinations((h,)+tt,2)):cut(dict.fromkeys((h,)+tt,1),a)
    iv=[]
    for B in F:
        for A in F:
            if A==B or not sub(A,B):continue
            fm=[g for g in F if g not in (A,B) and sub(A,g) and sub(g,B)]
            at=[p for p in P if p&(B^A)]
            mat=np.array([[int(bool(p&g)) for p in at] for g in fm],dtype=int).reshape(len(fm),len(at))
            iv.append((A,B,fm,at,mat))
    loss=[x for h in H if h not in T for j,x in enumerate(lit[h],1) for _ in range(comb(j-1,2))]
    Q0=comb(a-1,3)-sum(comb(v,3) for v in T.values()); start=monotonic()
    for target in range(0,Q0+1):
        gate=pool.id();atmost([-x for x in loss],len(loss)-Q0+target,[-gate])
        while s.solve(assumptions=[gate]):
            if monotonic()-start>55:print(S,a,"timed out at target",target,flush=True);s.delete();return
            model=set(s.get_model());z={**const,**{f:sum(x in model for x in xs) for f,xs in lit.items()}}
            # Check every interval, covers included. For non-covers reconstruct
            # a primal certificate exactly, or add a checked dual inequality.
            nc=0; ws={}; den=1
            for A,B,G,at,mat in iv:
                d=z[B]-z[A]
                if d<0:
                    cut({A:1,B:-1},0);nc+=1;continue
                if not G:
                    ws[A,B]=[Fr(d)]+[Fr(0)]*(len(at)-1);continue
                dem=np.array([z[g]-z[A] for g in G])
                r=linprog(np.zeros(len(at)),A_ub=-mat,b_ub=-dem,A_eq=[np.ones(len(at))],b_eq=[d],bounds=(0,None),method="highs")
                if r.success:
                    w=[Fr(float(x)).limit_denominator(10000) for x in r.x]
                    assert min(w)>=0 and sum(w)==d and all(sum(x for x,j in zip(w,row) if j)>=n for row,n in zip(mat,dem))
                    ws[A,B]=w;den=lcm(den,*(x.denominator for x in w))
                else:
                    r=linprog(-dem,A_ub=mat.T,b_ub=np.ones(len(at)),bounds=(0,None),method="highs")
                    assert r.success
                    y=[Fr(float(x)).limit_denominator(10000) for x in r.x]
                    m=lcm(*(x.denominator for x in y));u=[int(x*m) for x in y]
                    assert min(u)>=0 and max(sum(int(row[j])*x for x,row in zip(u,mat)) for j in range(len(at)))<=m
                    assert sum(int(n)*x for n,x in zip(dem,u))>m*d
                    t=Counter({g:x for g,x in zip(G,u) if x});t[A]+=m-sum(u);t[B]-=m
                    cut(t,0);nc+=1
                if nc>=4:break
            if nc:continue
            V=a**3-sum(z[h]**3 for h in H)
            for l in L:
                hs=[h for h in H if sub(l,h)]
                V-=3*(a-sum(z[h] for h in hs))*z[l]**2+2*(len(hs)-1)*z[l]**3
            Q=comb(a-1,3)-sum(comb(z[h],3) for h in H)
            if V<=0:
                s.add_clause([(-x if x in model else x) for xs in lit.values() for x in xs]);continue
            # Direct inverse-line-bundle expansion in LLPP simplicial generators.
            Y={}
            for f in L+H+[E]:
                u=z[f]-sum(t for g,t in Y.items() if sub(g,f))
                if u:Y[f]=u
            def binom(n,k):return prod(n-i for i in range(k))//factorial(k)
            def union(t):
                u=0
                for f in t:u|=f
                return u
            coeff=[1,0,0,0];volume=0
            for k in (1,2,3):
                for t in combinations_with_replacement(Y,k):
                    if not all(rank[union(ss)]>len(ss) for j in range(1,k+1) for ss in combinations(t,j)):continue
                    mult=Counter(t)
                    coeff[k]+=(-1)**k*prod(binom(Y[f],i) for f,i in mult.items())
                    if k==3:volume+=6*prod(Y[f]**i for f,i in mult.items())//prod(factorial(i) for i in mult.values())
            assert sum(coeff)==-Q and volume==V
            print(S,a,"first feasible big target",target,"V,Q",V,Q,"LLPP terms",coeff,"LLPP volume",volume,
                  "witness intervals,scale",len(ws),den,"empty witness",list(map(str,ws[0,E])),
                  "nonzero lines",[(l,z[l]) for l in L if z[l]],"nontraded positive planes",[(h,z[h]) for h in H if h not in T and z[h]],flush=True)
            s.delete();return
        s.add_clause([-gate]);print(S,a,"excluded Q <=",target,flush=True)
    s.delete()
for a in (6,7):
    for S in [(0,1,2),(0,2,3)]:experiment(S,a)
```
