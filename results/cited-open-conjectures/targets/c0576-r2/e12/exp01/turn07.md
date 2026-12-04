```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from math import comb, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

E=255
def sub(x,y): return x&y==x
def rf(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1: v|={u^i for u in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+rf(E^s)-3 for s in range(256)]
fl=[s for s in range(256) if all(rk[s|1<<i]>rk[s] for i in range(8) if not s>>i&1)]
P,L,R,H=[[s for s in fl if rk[s]==i] for i in range(1,5)]
hid={h:i+1 for i,h in enumerate(H)}
hs={f:[h for h in H if sub(f,h)] for f in P+L+R}
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z: continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
B=lambda t:t*(t-1)//2
def qval(l,c,Y,b):
    e=35-sum(b[h]==4 for h in H)
    for r,y in Y.items():
        for k in range(3,y+1):
            e+=comb(k-1,2)*(k-7+sum(b[h]-k for h in hs[r]))
    for k in range(2,c+1):
        above=[r for r in Y if sub(l,r)]
        n=k-8+sum(Y[r]-k for r in above)
        e-=(k-1)*(B(n+2)-sum(B(b[h]-k-sum(Y[r]-k for r in above if sub(r,h))) for h in hs[l]))
    return e

# Exact separation on [p,E]. If z_p<=u, weights w_g>=0 and each
# element outside p occurs with weight at most m, then
# sum w_g(z_g-u) <= m(8-u), provided sum w_g>=m.
def obstruction(p,u,ds):
    gs=[g for g,v in ds.items() if p!=g and sub(p,g) and v>u]
    if not gs: return None
    pts=[i for i in P if not i&p]
    A=np.array([[int(bool(i&g)) for g in gs] for i in pts])
    d=np.array([ds[g]-u for g in gs])
    res=linprog(-d,A_ub=A,b_ub=np.ones(len(pts)),bounds=(0,None),method="highs")
    assert res.success
    if -res.fun<=8-u+1e-8: return None
    w=[Fraction(float(t)).limit_denominator(100000) for t in res.x]
    den=lcm(*(q.denominator for q in w))
    w=[int(q*den) for q in w]
    assert min(w)>=0
    m=max(sum(a for a,g in zip(w,gs) if i&g) for i in pts)
    assert sum(w)>=m and sum(a*int(b) for a,b in zip(w,d))>m*(8-u)
    return {g:a for g,a in zip(gs,w) if a},m

common=[]
for p in P:
    h4=[h for h in hs[p] if h.bit_count()==4]
    for k in (3,5,7):
        for T in combinations(h4,k):
            if all(2*sum(bool(h&q) for h in T)<k for q in P if q!=p):
                common.append([-hid[h] for h in T])
disj={u:[T for T in combinations(hs[u],3) if all(x&y==u for x,y in combinations(T,2))]
      for u in L}
start=monotonic()
for c,l in product((4,3),(3,129)):
    through=[r for r in R if sub(l,r)]
    outside=[r for r in R if rk[l|r]==5]
    stab=[g for g in perms if g[l]==l]
    seeds=set()
    for k in range(3):
        for T in combinations(outside,k):
            if any(rk[r|s]!=5 for r,s in combinations(T,2)): continue
            if k==2 and any(all(rk[r|s]==5 for s in T) for r in through): continue
            for yy in product(range(3,min(4,7-c)+1),repeat=k):
                for up in ([0]+through if c==3 else [0]):
                    seeds.add(tuple(sorted([(r,c+int(r==up)) for r in through]+list(zip(T,yy)))))
    counts=Counter(); ex=None; checks=0; learnt=0
    while seeds and monotonic()-start<275:
        S=min(seeds); O={tuple(sorted((g[r],y) for r,y in S)) for g in stab}
        assert O<=seeds
        seeds-=O; Y=dict(S)
        group=[g for g in stab if tuple(sorted((g[r],y) for r,y in S))==S]
        def ub(f): return 0 if rk[f]<2 else (c if f==l else 4-c) if rk[f]==2 else Y.get(f,2)
        b={h:max([0]+[v for r,v in S if sub(r,h)]+[
            v+w-ub(r&s) for (r,v),(s,w) in combinations(S,2) if sub(r|s,h)]) for h in H}
        assert max(b.values())<=4
        ds0={l:c,**Y,**b}
        q0=qval(l,c,Y,b)
        weights={}
        for h,t in b.items():
            if t==4: continue
            bb=dict(b); bb[h]=4
            weights[h]=qval(l,c,Y,bb)-q0
        lits=[(hid[h] if w>0 else -hid[h]) for h,w in weights.items() for _ in range(abs(w))]
        limit=-1-q0-sum(min(0,w) for w in weights.values())
        cls=list(common)+[[hid[h]] for h in H if b[h]==4]
        cls.extend([-hid[h] for h in T] for u in L if u!=l for T in disj[u])
        for r in R:
            u=ub(r)
            for k in range(len(hs[r])+1):
                for T in combinations(hs[r],k):
                    if sum(max(0,(4 if h in T else b[h])-u) for h in hs[r])>8-u:
                        cls.append([-hid[h] for h in T])
        if limit<0: cls.append([])
        elif limit<len(lits):
            cls+=CardEnc.atmost(lits,bound=limit,top_id=len(H),encoding=EncType.totalizer).clauses
        with Solver(name='g4',bootstrap_with=cls) as sol:
            state="UNSAT"
            while sol.solve():
                if monotonic()-start>275:
                    state="time-limited";break
                checks+=1
                model=set(sol.get_model())
                sel={h for h in H if hid[h] in model and b[h]<4}
                ds={**ds0,**dict.fromkeys(sel,4)}
                assert qval(l,c,Y,ds)<=-1
                new=set()
                for p in [0]+P+L:
                    u=ub(p)
                    cert=obstruction(p,u,ds)
                    if cert is None: continue
                    w,m=cert
                    # Keep only upgrades actually needed for this exact
                    # contradiction, then apply the branch stabilizer.
                    limit0=m*(8-u)-sum(a*(ds0[g]-u) for g,a in w.items())
                    gains=sorted(((a*(4-b[g]),g) for g,a in w.items() if g in sel),reverse=True)
                    T=[]; score=0
                    for gain,h in gains:
                        if score>limit0: break
                        T.append(h); score+=gain
                    assert score>limit0
                    new.update(tuple(sorted(-hid[g[h]] for h in T)) for g in group)
                if not new:
                    state="packing survivor"
                    if ex is None: ex=(S,sorted(sel),qval(l,c,Y,ds))
                    break
                for clause in new: sol.add_clause(clause)
                learnt+=len(new)
        counts[state,0]+=1; counts[state,1]+=len(O)
    print("l,c",l,c,"orbits / labelled per line",
          {k:(counts[k,0],counts[k,1]) for k,_ in counts},
          "unprocessed",len(seeds),"SAT models",checks,"certified clauses",learnt,
          "first survivor (rank-3 heights, upgraded hyperplanes, Q)",ex,
          "seconds",round(monotonic()-start,1),flush=True)
```
