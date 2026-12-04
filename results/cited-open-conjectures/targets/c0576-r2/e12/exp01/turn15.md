```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import comb,lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import ITotalizer
from pysat.formula import IDPool

E=255
def sub(x,y):return x&y==x
def pr(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1:v|={w^i for w in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+pr(E^s)-3 for s in range(256)]
fl=[f for f in range(256) if all(rk[f]<rk[f|1<<i] for i in range(8) if not f>>i&1)]
P,L,R,H=[[f for f in fl if rk[f]==k] for k in range(1,5)]
I={(p,b):[g for g in fl if p!=g!=b and sub(p,g) and sub(g,b)] for p,b in combinations(fl,2) if sub(p,b)}
parts=[]
for (p,b),gs in I.items():
    if rk[b]-rk[p]<2:continue
    atoms={g for g in gs if rk[g]==rk[p]+1}
    choices={g:{x for x in atoms if sub(x,g)} for g in gs}
    def partition(A,W):
        if not A:
            F=tuple(g for g in W if rk[g]>=2)
            if len(F)>1:parts.append((p,b,F))
            return
        a=min(A)
        for g,C in choices.items():
            if a in C and C<=A:partition(A-C,W+(g,))
    partition(atoms,())
tri=[t for t in combinations(R,3) if all(rk[x|y]==5 for x,y in combinations(t,2))]
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z:continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
def C(n,k):return comb(n,k) if n>=k else 0

def test(B,h,seconds):
    start=monotonic();gap=8-h
    G=[g for g in perms if g[B]==B]
    hh={r:[f for f in H if sub(r,f)] for r in R}
    internal=[r for r in R if sub(r,B)]
    up={f:0 if rk[f]<=1 else 1 if rk[f]==2 else h for f in fl}
    up[E]=8
    for f in R+H:
        if not sub(f,B):up[f]=min(h,gap+up[f&B])
    sol=Solver(name="g4");pool=IDPool()
    one=pool.id();sol.add_clause([one])
    def add(seq):
        a=set(seq)
        if one in a or any(-i in a for i in a):return
        a.discard(-one);sol.add_clause(list(a))
    def Z(f,k):
        if k<=0:return one
        if k>up[f]:return -one
        if f==E or f==B:return one
        return pool.id((f,k))
    @lru_cache(None)
    def total(ls):
        if len(ls)<=1:return ls
        t=ITotalizer(lits=list(ls),ubound=len(ls),top_id=pool.top)
        pool.top=t.top_id;sol.append_formula(t.cnf.clauses)
        out=tuple(t.rhs);t.delete();return out
    def atmost(ls,k,cond=()):
        ls=tuple(sorted(x for x in ls if x!=-one))
        k-=ls.count(one);ls=tuple(x for x in ls if x!=one)
        if k<0:add(cond)
        elif k<len(ls):add([*cond,-total(ls)[k]])
    for (p,b),gs in I.items():
        if not gs:
            for k in range(1,up[p]+1):add([-Z(p,k),Z(b,k)])
    for f in L+R+H:
        for k in range(2,up[f]+1):add([-Z(f,k),Z(f,k-1)])
        if not sub(f,B):
            for k in range(gap+1,up[f]+1):add([-Z(f,k),Z(B&f,k-gap)])
    add([Z(l,1) for l in L])
    for T in tri:add([-Z(r,3) for r in T])
    for p,b,S in parts:
        ls=tuple(Z(g,k) for g in S for k in range(1,up[g]+1))
        for u in range(up[p]+1):
            for v in ([8] if b==E else [h] if b==B else range(u,up[b]+1)):
                atmost(ls,v+(len(S)-1)*u,(Z(p,u+1),Z(b,v+1)))
    reward=[];loss=[]
    # Vandermonde groups the contributions of hyperplanes meeting B
    # in an internal triple r. Their excesses over z_r sum to <=gap.
    for r in internal:
        for j in range(3,h+1):reward.extend([Z(r,j)]*((7-h)*C(j-1,2)))
        for t in range(2,gap+1):
            bvar=pool.id()
            for j in range(h+1):
                add([-bvar,-Z(r,j)]+[Z(f,j+t) for f in hh[r] if f!=B])
            for j in range(1,h-t+1):
                w=(j-1)+(int(t==3))
                if w:
                    a=pool.id();add([-a,bvar]);add([-a,Z(r,j)])
                    reward.extend([a]*w*(2 if t==3 and False else 1))
                    # C(t,2) increases by two, not one, at t=3.
                    if t==3:reward.extend([a]*(j-1))
    for f in H:
        if f!=B and rk[f&B]<3:
            for j in range(4,up[f]+1):reward.extend([Z(f,j)]*C(j-1,3))
    # For exact external height y, its reward is base - slope*excess,
    # including NEGATIVE rewards; excess lies between zero and 8-y.
    for r in R:
        if r in internal:continue
        for y in range(3,up[r]+1):
            slope=C(y,3)
            base=sum(C(k-1,2)*(7-k-len(hh[r])*(y-k)) for k in range(3,y+1))
            ls=[Z(f,j) for f in hh[r] for j in range(y+1,up[f]+1)]
            for j in range(1,max(base,0)+1):
                a=pool.id();add([-a,Z(r,y)]);add([-a,-Z(r,y+1)])
                atmost(ls,(base-j)//slope,(-a,));reward.append(a)
            for j in range(1,max(0,slope*(8-y)-base)+1):
                a=pool.id()
                atmost(ls,(base+j-1)//slope,(a,-Z(r,y),Z(r,y+1)))
                loss.append(a)
    target=36-C(h,4)
    atmost([-s for s in reward]+loss,len(reward)-target)
    def exact(z):
        return 35-sum(C(z[f],4) for f in H)+sum(
            C(k-1,2)*(k-7+sum(z[f]-k for f in hh[r])) for r in R for k in range(3,z[r]+1))
    def sep(z):
        failures=[]
        for (p,b),gs in I.items():
            ys=[g for g in gs if z[g]>z[p]]
            if not ys or rk[b]-rk[p]<3:continue
            ats=[g for g in gs if rk[g]==rk[p]+1]
            M=np.array([[sub(a,g) for g in ys] for a in ats],dtype=int)
            ds=np.array([z[g]-z[p] for g in ys])
            res=linprog(-ds,A_ub=M,b_ub=np.ones(len(ats)),bounds=(0,None),method="highs")
            assert res.success
            if -res.fun<=z[b]-z[p]+1e-8:continue
            w=[Fraction(float(x)).limit_denominator(10000) for x in res.x]
            den=lcm(*(x.denominator for x in w));weights=[int(den*x) for x in w]
            m=max(sum(v for v,g in zip(weights,ys) if sub(a,g)) for a in ats)
            assert min(weights)>=0 and sum(v*d for v,d in zip(weights,ds))>m*(z[b]-z[p])
            failures.append((p,b,[(g,v) for g,v in zip(ys,weights) if v],m))
        return failures
    reps=[];todo=set(internal)
    while todo:
        r=min(todo);todo-={g[r] for g in G};reps.append(r)
    cnt=Counter();evidence=None
    for y in range(h,-1,-1):
        for r in reps if y else reps[:1]:
            if monotonic()-start>=seconds:cnt["unstarted"]+=1;continue
            ass=[-Z(s,y+1) for s in internal]+[Z(r,y)]
            while True:
                sol.conf_budget(3000)
                sat=sol.solve_limited(assumptions=ass)
                if sat is None:
                    if monotonic()-start>=seconds:cnt["budget"]+=1;break
                    continue
                if not sat:cnt["UNSAT"]+=1;break
                m=set(sol.get_model())
                z={f:sum(Z(f,k) in m for k in range(1,up[f]+1)) for f in fl}
                q=exact(z);assert q<0,(B,h,y,r,q)
                fails=sep(z);cnt["Q-negative models"]+=1
                if not fails:
                    @lru_cache(None)
                    def V(p,b):
                        if not I[p,b]:return 1
                        a=(b&~p)&-(b&~p)
                        return sum((z[p]-z[g]+(z[b]-z[p])*bool(g&a))*C(rk[b]-rk[p]-2,rk[g]-rk[p]-1)*V(p,g)*V(g,b) for g in I[p,b])
                    cnt["passed separation"]+=1
                    if evidence is None:evidence=(y,r,q,V(0,E),[(f,z[f]) for f in L+R+H if z[f]])
                    break
                for p,b,W,mult in fails:
                    # W gives a valid weighted inequality at ALL heights.
                    if sum(v for _,v in W)>30:continue
                    for pp,bb,WW in {(g[p],g[b],tuple(sorted((g[f],v) for f,v in W))) for g in G}:
                        ls=[Z(f,k) for f,v in WW for k in range(1,up[f]+1) for _ in range(v)]
                        for u in range(up[pp]+1):
                            for v in ([8] if bb==E else [h] if bb==B else range(u,up[bb]+1)):
                                atmost(ls,mult*v+(sum(a for _,a in WW)-mult)*u,(Z(pp,u+1),Z(bb,v+1)))
                if monotonic()-start>=seconds:cnt["budget"]+=1;break
    print("B,h",B,h,"branches",h*len(reps)+1,dict(cnt),"first unexcluded",evidence,
          "seconds",round(monotonic()-start,1),flush=True)
    total.cache_clear();sol.delete()
for B in (135,15,158):test(B,6,24)
for B in (135,15,158):test(B,5,65)
```
