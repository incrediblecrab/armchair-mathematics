```python
from itertools import combinations as C, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

E=255
def sub(x,y): return x&y==x
def mask(xs): return sum(1<<(i-1) for i in xs)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
lines={mask((i,j,i^j)) for i,j in C(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in lines else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
L,R,H=([s for s in F if rk[s]==k] for k in (2,3,4))
grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([mask(p[j] for j in range(8) if s>>j&1) for s in range(256)])
left={t for t in C(R,3) if all(rk[x|y]==5 for x,y in C(t,2))}
reps=[]
while left:
    t=min(left); left-={tuple(sorted(g[x] for x in t)) for g in grp}
    an=[]
    for A in F:
        X=tuple(A&x for x in t); G=tuple(cl[A|x] for x in t)
        if max(map(rk.__getitem__,X))<=2 and all(g&h==A for g,h in C(G,2)): an.append((A,X,G))
    if all(min(map(rk.__getitem__,X))==2 for A,X,G in an): reps.append((t,*an[0]))
cov=[(x,y) for x in F for y in F if rk[y]==rk[x]+1 and sub(x,y)]
pairs=[(x,y,x&y,cl[x|y]) for x,y in C(F,2) if not sub(x,y) and not sub(y,x)]
ints=[]
for A in F:
    for B in F:
        if rk[B]-rk[A]<2 or not sub(A,B): continue
        mid=[s for s in F if s not in (A,B) and sub(A,s) and sub(s,B)]
        atoms=[s for s in mid if rk[s]==rk[A]+1]
        ints.append((A,B,mid,atoms,np.array([[int(sub(s,g)) for s in atoms] for g in mid])))
def run(t,A,X,G):
    lo={s:0 for s in F}; hi={s:0 if rk[s]<=1 else 1 if rk[s]==2 else 8 if s==E else 4 for s in F}
    for s,k in [(E,8),(A,2),*zip(t,[3]*3),*zip(X,[1]*3),*zip(G,[4]*3)]: lo[s]=hi[s]=k
    while True:
        old=sum(hi[s]-lo[s] for s in F)
        for x,y,i,j in pairs:
            lo[j]=max(lo[j],lo[x]+lo[y]-hi[i]); lo[i]=max(lo[i],lo[x]+lo[y]-hi[j])
            hi[x]=min(hi[x],hi[i]+hi[j]-lo[y]); hi[y]=min(hi[y],hi[i]+hi[j]-lo[x])
        for x,y in cov: hi[x]=min(hi[x],hi[y]); lo[y]=max(lo[y],lo[x])
        assert all(lo[s]<=hi[s] for s in F)
        if old==sum(hi[s]-lo[s] for s in F): break
    cnf=[[1]]; n=1; bits={}
    def new():
        nonlocal n
        n+=1; return n
    def b(s,k):
        if k<=lo[s]: return 1
        if k>hi[s]: return -1
        if (s,k) not in bits: bits[s,k]=new()
        return bits[s,k]
    def clause(ls):
        ss=set(ls)
        if 1 in ss or any(-i in ss for i in ss): return
        cnf.append(sorted(ss-{-1}))
    def and2(x,y):
        if x==-1 or y==-1: return -1
        if x==1: return y
        if y==1: return x
        z=new(); clause([-x,-y,z]); clause([x,-z]); clause([y,-z]); return z
    for s in F:
        for k in range(lo[s]+2,hi[s]+1): clause([-b(s,k),b(s,k-1)])
    for x,y in cov:
        for k in range(lo[x],hi[x]+1): clause([-b(x,k),b(y,k)])
    for x,y,i,j in pairs:
        for a in range(lo[x],hi[x]+1):
            for d in range(lo[y],hi[y]+1):
                for v in range(lo[i],hi[i]+1):
                    clause([-b(x,a),-b(y,d),b(i,v+1),b(j,a+d-v)])
    # All partition cuts for all intervals: for each choice of lower value
    # a=z(A), attach a small exact unary sum circuit for atom increments.
    # The more expensive fractional packing cuts are separated on demand.
    for P,B,mid,atoms,_ in ints:
        for a in range(lo[P],hi[P]+1):
            lits=[b(s,k) for s in atoms for k in range(a+1,hi[s]+1)]
            fixed=lits.count(1); lits=[i for i in lits if i not in (1,-1)]
            if not lits and fixed==0: continue
            from pysat.card import ITotalizer
            with ITotalizer(lits=lits,ubound=min(len(lits),hi[B]-a+1),top_id=n) if lits else ITotalizer(lits=[],ubound=0,top_id=n) as tt:
                if lits:
                    n=max(tt.top_id,n); cnf.extend(tt.cnf.clauses)
                for k in range(lo[B],hi[B]+1):
                    cap=k-a-fixed
                    if cap>=len(lits): continue
                    clause([b(P,a+1),b(B,k+1)]+([] if cap<0 else [-tt.rhs[cap]]))
    # At h=4 and z(line)<=1: Q=35-H4-4R3-9R4+incidences(R3,H4).
    terms=[b(h,4) for h in H]+[b(r,3) for r in R]*4+[b(r,4) for r in R]*9
    cap=len(terms)-36
    bad=[-i for i in terms]+[and2(b(r,3),b(h,4)) for r in R for h in H if sub(r,h)]
    cap-=bad.count(1); bad=[i for i in bad if abs(i)>1]
    if cap<0: return "UNSAT arithmetic",0
    if cap<len(bad):
        # Distinct proxies are used for repeated weighted occurrences.
        count=Counter(); bs=[]
        for i in bad:
            count[i]+=1
            if count[i]==1: bs.append(i)
            else:
                j=new(); clause([-i,j]); clause([i,-j]); bs.append(j)
        formula=CardEnc.atmost(bs,cap,top_id=n,encoding=EncType.cardnetwrk)
        cnf.extend(formula.clauses)
    start=monotonic(); seps=0
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        timer=Timer(8,sol.interrupt); timer.start()
        try:
            while True:
                ret=sol.solve_limited(expect_interrupt=True)
                if ret is not True: return ("UNSAT" if ret is False else "timeout"),seps
                pos=set(i for i in sol.get_model() if i>0)
                z={s:lo[s]+sum(b(s,k) in pos for k in range(lo[s]+1,hi[s]+1)) for s in F}
                violated=False
                for P,B,mid,atoms,M in ints:
                    w=np.array([z[g]-z[P] for g in mid])
                    if w.sum()<=z[B]-z[P]: continue
                    if len(mid)==len(atoms):
                        assert sum(w)<=z[B]-z[P]; continue
                    p=linprog(-w,A_ub=M.T,b_ub=np.ones(len(atoms)),method='highs')
                    if -p.fun<=z[B]-z[P]+1e-8: continue
                    coeff=[Fraction(float(x)).limit_denominator(10000) for x in p.x]
                    assert min(coeff)>=0 and all(sum(v for v,f in zip(coeff,mid) if sub(s,f))<=1 for s in atoms)
                    assert sum(v*(z[g]-z[P]) for v,g in zip(coeff,mid))>z[B]-z[P]
                    assert sum(coeff)>=1
                    cut=[b(P,z[P]+1),b(B,z[B]+1)]+[-b(g,z[g]) for v,g in zip(coeff,mid) if v]
                    sol.add_clause([i for i in cut if i!=-1])
                    violated=True; seps+=1
                if not violated: return ("NEGATIVE probe", {lab(s):k for s,k in z.items() if k}),seps
        finally: timer.cancel()
start=monotonic()
for i,rep in enumerate(reps):
    print(i,tuple(map(lab,rep[0])),run(*rep),"elapsed",round(monotonic()-start,1),flush=True)
```
