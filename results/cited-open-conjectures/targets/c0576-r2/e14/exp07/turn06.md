```python
from itertools import combinations, product, permutations
from collections import Counter
from fractions import Fraction
from math import comb, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
try:
    from pysat.pb import PBEnc
except (ImportError, AssertionError):
    PBEnc=None

def run(S,a,b,sec):
    P=[1<<i for i in range(8)]; L=[sum(t) for t in combinations(P,2)]
    quad=[15,51,195,60,204]; sub=lambda x,y:x&y==x
    H=sorted(quad+[sum(t) for t in combinations(P,3) if not any(sub(sum(t),h) for h in quad)])
    T={sum(1<<(2*i+j) for i,j in zip(S,t)):b+1-2*(sum(t)%2) for t in product((0,1),repeat=3)}
    F=[0]+P+L+H+[255]; fixed={0:0,255:a,**dict.fromkeys(P,0),**T}
    # Exact one-plane upper bounds at [0,E] and [p,E] from the traded demands alone.
    cap={}
    for g in L+H:
        if g in T:continue
        cap[g]=min([a-3]+[v for h,v in T.items() if sub(g,h)])
        for A in [0]+[p for p in P if p&g]:
            ts=[h for h in T if sub(A,h)]
            for m in (1,2):
                # Fixed four even demands with multiplicity 2, or one/two disjoint demands.
                opts=([tuple(h for h in ts if T[h]==b+1)] if m==2 else
                      [u for k in (1,2) for u in combinations(ts,k)])
                for u in opts:
                    if all(sum(bool(p&h) for h in u)+m*bool(p&g)<=m for p in P if p!=A):
                        cap[g]=min(cap[g],(m*a-sum(T[h] for h in u))//m)
    pl=IDPool(); s=Solver(name="cadical195")
    true=pl.id();s.add_clause([true]); X={}
    for g,m in cap.items():
        X[g]=[pl.id() for _ in range(m)]
        for x,y in zip(X[g],X[g][1:]):s.add_clause([-y,x])
    def ge(g,j):
        if j<=0:return true
        if g in fixed:return true if fixed[g]>=j else -true
        return X[g][j-1] if j<=cap[g] else -true
    def mx(g):return fixed[g] if g in fixed else cap[g]
    def pb(C,bound):
        D=Counter()
        for x,k in C.items():
            if k<0:x,k,bound=-x,-k,bound-k
            if x==true:bound-=k
            elif x!=-true and k:D[x]+=k
        for x in list(D):
            if x>0 and -x in D:
                m=min(D[x],D[-x]);D[x]-=m;D[-x]-=m;bound-=m
        D={x:k for x,k in D.items() if k}
        if bound<0:s.add_clause([]);return
        if sum(D.values())<=bound:return
        if PBEnc is not None:
            cl=PBEnc.atmost(lits=list(D),weights=list(D.values()),bound=bound,vpool=pl).clauses
        else:
            ls=[x for x,k in D.items() for _ in range(k)]
            cl=CardEnc.atmost(ls,bound,vpool=pl,encoding=EncType.kmtotalizer).clauses
        for u in cl:s.add_clause(u)
    seen=set()
    def cut(terms):
        key=tuple(sorted((g,k) for g,k in terms.items() if k and g))
        if key in seen:return
        seen.add(key);c=Counter();r=0
        for g,k in key:
            if g in fixed:r-=k*fixed[g]
            else:
                for x in X[g]:c[x]+=k
        pb(c,r)
    LH={l:[h for h in H if sub(l,h)] for l in L}
    for l,hs in LH.items():cut({**dict.fromkeys(hs,1),l:1-len(hs),255:-1})
    for h in H:
        ls=[l for l in L if sub(l,h)]
        for p in P:
            if p&h:cut({**{l:1 for l in ls if p&l},h:-1})
        for x,y in combinations(ls,2):
            if not x&y:cut({x:1,y:1,h:-1})
    # Preload all disjoint plane packings (after contraction by a point, too).
    for A in [0]+P:
        hs=[h for h in H if sub(A,h)]
        for j in (2,3):
            for u in combinations(hs,j):
                if all(x&y==A for x,y in combinations(u,2)) and sum(map(mx,u))>a:
                    cut({**dict.fromkeys(u,1),255:-1})
    # Loss = C3(a-1)-Q. Encode it exactly, with an AND for each
    # [c_l>=j] [b_h>=t], t>j. Monotonicity c_l<=b_h was imposed above.
    loss=Counter()
    for h in H:
        for j in range(3,mx(h)+1):loss[ge(h,j)]+=comb(j-1,2)
    for l in L:
        for j in range(2,mx(l)+1):
            g=ge(l,j);loss[g]+=(j-1)*(a-1-j)
            for h in LH[l]:
                for t in range(j+1,mx(h)+1):
                    x=ge(h,t)
                    if x==true:y=g
                    else:
                        y=pl.id();s.add_clause([-y,g]);s.add_clause([-y,x]);s.add_clause([y,-g,-x])
                    loss[y]-=j-1
    pb({x:-k for x,k in loss.items()},-comb(a-1,3)-1)
    perms=[[1<<(2*pi[i]+(j^f[i])) for i in range(4) for j in range(2)]
           for pi in permutations(range(4)) if set(pi[2:])=={2,3} and set(map(pi.__getitem__,S))==set(S)
           for f in product(range(2),repeat=4) if sum(f[i] for i in S)%2==0]
    autom=[{g:sum(row[i] for i in range(8) if g>>i&1) for g in F} for row in perms]
    iv=[]
    for A in [0]+P:
        G=[g for g in L+H if sub(A,g)]
        at=[p for p in P if p!=A]
        mat=np.array([[int(bool(p&g)) for p in at] for g in G])
        iv.append((A,G,at,mat))
    start=monotonic();count=0
    while monotonic()-start<sec:
        s.conf_budget(3500);ok=s.solve_limited()
        if ok is None:continue
        if not ok:
            print(S,a,b,"Q<0 UNSAT","models",count,"distinct cuts",len(seen),flush=True);break
        truth=set(s.get_model());z={**fixed,**{g:sum(x in truth for x in xs) for g,xs in X.items()}}
        Q=comb(a-1,3)-sum(comb(z[h],3) for h in H)
        for l,hs in LH.items():
            c=z[l];Q+=(1-a+sum(z[h] for h in hs))*comb(c,2)-2*(len(hs)-1)*comb(c+1,3)
        assert Q==comb(a-1,3)-sum(k for x,k in loss.items() if x in truth) and Q<0
        count+=1;before=len(seen)
        for A,G,at,mat in iv:
            dem=[z[g] for g in G];r=linprog(-np.array(dem),A_ub=mat.T,b_ub=np.ones(len(at)),bounds=(0,None),method="highs")
            assert r.success
            if -r.fun<=a+1e-7:continue
            y=[Fraction(float(v)).limit_denominator(1000) for v in r.x];m=lcm(*(x.denominator for x in y))
            w=[int(x*m) for x in y]
            assert min(w)>=0 and all(sum(t*int(row[j]) for t,row in zip(w,mat))<=m for j in range(len(at)))
            assert sum(t*d for t,d in zip(w,dem))>a*m
            for perm in autom:
                cut({**{perm[g]:t for g,t in zip(G,w) if t},255:-m})
        if before==len(seen):
            V=a**3-sum(z[h]**3 for h in H)
            for l,hs in LH.items():
                c=z[l];V-=3*(a-sum(z[h] for h in hs))*c*c+2*(len(hs)-1)*c**3
            print(S,a,b,"survivor V,Q",V,Q,[(g,z[g]) for g in L+H if z[g]],flush=True);break
    else:print(S,a,b,"unresolved","models",count,"cuts",len(seen),flush=True)
    s.delete()
print("weighted PB engine",PBEnc is not None,flush=True)
for a,b in [(8,2),(8,3),(9,3),(10,4),(11,4),(12,5),(9,2),(10,3),(12,4)]:
    for S in [(0,1,2),(0,2,3)]:run(S,a,b,11)
```
