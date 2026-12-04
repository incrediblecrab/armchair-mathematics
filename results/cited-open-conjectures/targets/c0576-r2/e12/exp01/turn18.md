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
tri=[t for t in combinations(R,3) if all(rk[x|y]==5 for x,y in combinations(t,2))]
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
        for g,C0 in choices.items():
            if a in C0 and C0<=A:partition(A-C0,W+(g,))
    partition(atoms,())
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z:continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
def BB(x):return x*(x-1)//2
def C(x,k):return comb(x,k) if x>=k else 0
hh={r:[f for f in H if sub(r,f)] for r in R}
rs={l:[r for r in R if sub(l,r)] for l in L}
hs={l:[h for h in H if sub(l,h)] for l in L}
def exact(z):
    q=35-sum(C(z[f],4) for f in H)
    for r in R:
        for k in range(3,z[r]+1):
            q+=C(k-1,2)*(k-7+sum(z[f]-k for f in hh[r]))
    for l in L:
        for k in range(2,z[l]+1):
            q-=(k-1)*(BB(k-6+sum(z[r]-k for r in rs[l]))-
             sum(BB(z[b]-k-sum(z[r]-k for r in rs[l] if sub(r,b))) for b in hs[l]))
    return q
def volume(z):
    @lru_cache(None)
    def V(p,b):
        if not I[p,b]:return 1
        a=(b&~p)&-(b&~p)
        return sum((z[p]-z[g]+(z[b]-z[p])*bool(g&a))*C(rk[b]-rk[p]-2,rk[g]-rk[p]-1)*V(p,g)*V(g,b) for g in I[p,b])
    return V(0,E)
def separation(z):
    out=[]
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
        lhs=sum(v*int(d) for v,d in zip(weights,ds))
        assert min(weights)>=0 and lhs>m*(z[b]-z[p])
        out.append((p,b,tuple((g,v) for g,v in zip(ys,weights) if v),m,lhs,m*(z[b]-z[p])))
    return out
z=dict.fromkeys(fl,0);z.update({E:8,3:3,12:2})
for r in R:z[r]=3*sub(3,r)+2*sub(12,r)
for f in H:z[f]=3*sub(3,f)+2*sub(12,f)
for f in (15,29,108,158,204):z[f]=5
print("turn-17 candidate Q,V and exact weighted obstructions",exact(z),volume(z),separation(z),flush=True)

def test(l,u,secs):
    start=monotonic();G=[g for g in perms if g[l]==l and g[u]==u]
    lo={f:0 for f in fl};hi={f:0 if rk[f]<2 else 2 if f in L else 5 for f in fl}
    lo[E]=hi[E]=8;lo[l]=hi[l]=3;lo[u]=hi[u]=2
    for f in R+H:
        if sub(l|u,f):lo[f]=5
    for _ in range(20):
        old=(lo.copy(),hi.copy())
        for p,b in I:lo[b]=max(lo[b],lo[p]);hi[p]=min(hi[p],hi[b])
        for p,b,S in parts:
            t=len(S)-1;a=sum(lo[f] for f in S)
            lo[b]=max(lo[b],a-t*hi[p]);lo[p]=max(lo[p],-((hi[b]-a)//t))
            v=hi[b]+t*hi[p]-a
            for f in S:hi[f]=min(hi[f],lo[f]+v)
        for r in R:
            for t in L:
                if rk[r|t]==5:hi[r]=min(hi[r],7-lo[t]);hi[t]=min(hi[t],7-lo[r])
        for T in tri:
            for i in range(3):
                if min(lo[T[(i+1)%3]],lo[T[(i+2)%3]])>=3:hi[T[i]]=min(hi[T[i]],2)
        assert all(lo[f]<=hi[f] for f in fl)
        if old==(lo,hi):break
    sol=Solver(name="g4");pool=IDPool()
    one=pool.id();sol.add_clause([one])
    def add(seq):
        a=set(seq)
        if one in a or any(-i in a for i in a):return
        a.discard(-one);sol.add_clause(list(a))
    def Z(f,k):
        if k<=lo[f]:return one
        if k>hi[f]:return -one
        return pool.id((f,k))
    @lru_cache(None)
    def total(ls):
        if len(ls)<=1:return ls
        t=ITotalizer(lits=list(ls),ubound=len(ls),top_id=pool.top)
        pool.top=t.top_id;sol.append_formula(t.cnf.clauses)
        out=tuple(t.rhs);t.delete();return out
    def atmost(ls,k,cond=()):
        if one in cond:return
        ls=tuple(sorted(x for x in ls if x!=-one))
        k-=ls.count(one);ls=tuple(x for x in ls if x!=one)
        if k<0:add(cond)
        elif k<len(ls):add([*cond,-total(ls)[k]])
    for p,b in I:
        if rk[b]==rk[p]+1:
            for j in range(lo[p],hi[p]+1):add([-Z(p,j),Z(b,j)])
    for f in L+R+H:
        for k in range(lo[f]+2,hi[f]+1):add([-Z(f,k),Z(f,k-1)])
    for T in tri:add([-Z(f,3) for f in T])
    for t in L:
        for r in R:
            if rk[r|t]==5:
                for k in range(1,hi[t]+1):add([-Z(t,k),-Z(r,8-k)])
    for ts in combinations(L,3):
        if all(not(x&y) for x,y in combinations(ts,2)):
            atmost([Z(t,k) for t in ts for k in range(1,hi[t]+1)],7)
    def pack(p,b,W,m):
        ls=tuple(Z(g,k) for g,w in W for k in range(1,hi[g]+1) for _ in range(w))
        for a in range(lo[p],hi[p]+1):
            for v in range(max(a,lo[b]),hi[b]+1):
                atmost(ls,m*v+(sum(w for g,w in W)-m)*a,(Z(p,a+1),Z(b,v+1)))
    for p,b,S in parts:pack(p,b,[(g,1) for g in S],1)
    score=Counter()
    def effect(w,cond,ls=(),low=None,high=None):
        if not w or -one in cond:return
        cond=tuple(sorted(set(t for t in cond if t!=one)))
        if any(-t in cond for t in cond):return
        n=ls.count(one);ls=tuple(x for x in ls if x not in (-one,one))
        if low is not None:low-=n
        if high is not None:high-=n
        if low is not None and low>len(ls) or high is not None and high<0:return
        if low is not None and low<=0:low=None
        if high is not None and high>=len(ls):high=None
        tests=list(cond)
        if low is not None:
            v=pool.id()
            if w>0:atmost([-x for x in ls],len(ls)-low,(-v,))
            else:atmost(ls,low-1,(v,))
            tests.append(v)
        if high is not None:
            v=pool.id()
            if w>0:atmost(ls,high,(-v,))
            else:atmost([-x for x in ls],len(ls)-high-1,(v,))
            tests.append(v)
        if len(tests)<=1:a=next(iter(tests),one)
        else:
            a=pool.id()
            if w>0:
                for t in tests:add([-a,t])
            else:add([a]+[-t for t in tests])
        score[a]+=w
    def exc(fs,y):return tuple(Z(f,j) for f in fs for j in range(y+1,hi[f]+1))
    for b in H:
        for j in range(4,hi[b]+1):effect(C(j-1,3),[Z(b,j)])
    for r in R:
        for y in range(max(3,lo[r]),hi[r]+1):
            cond=[Z(r,y),-Z(r,y+1)]
            effect(sum(C(k-1,2)*(7-k-len(hh[r])*(y-k)) for k in range(3,y+1)),cond)
            for x in exc(hh[r],y):effect(-C(y,3),cond+[x])
    for t in L:
        for c in range(max(2,lo[t]),hi[t]+1):
            cond=[Z(t,c),-Z(t,c+1)]
            ls=exc(rs[t],c)
            def F(s):return sum((k-1)*BB(k-6+len(rs[t])*(c-k)+s) for k in range(2,c+1))
            effect(F(0),cond)
            for s in range(1,9-c):effect(F(s)-F(s-1),cond,ls,low=s)
            for b in hs[t]:
                inside=[r for r in rs[t] if sub(r,b)]
                ls=exc(inside,c)
                def J(v):return -sum((k-1)*BB(v-(len(inside)-1)*(c-k)) for k in range(2,c+1))
                effect(J(0),cond)
                for v in range(1,hi[b]-c+1):
                    for y in range(max(lo[b],v+c),hi[b]+1):
                        effect(J(v)-J(v-1),cond+[Z(b,y),-Z(b,y+1)],ls,high=y-c-v)
    const=score.pop(one,0)
    for a in list(score):
        if a<0:const+=score[a];score[-a]-=score.pop(a)
    for a,w in list(score.items()):
        if w<0:const+=w;score[-a]=-w;del score[a]
    ls=tuple(-a for a,w in score.items() for _ in range(w))
    atmost(ls,len(ls)+const-36)
    cnt=Counter();seen=set();state="budget";ex=None
    while monotonic()-start<secs:
        sol.conf_budget(2000);ans=sol.solve_limited()
        if ans is None:continue
        if not ans:state="UNSAT";break
        model=set(sol.get_model())
        z={f:sum(Z(f,k) in model for k in range(1,hi[f]+1)) for f in fl}
        q=exact(z);assert q<0
        V=volume(z);cnt["Q-negative models"]+=1
        bad=separation(z)
        if bad:
            for p,b,W,m,_,_ in bad:
                for key in {(g[p],g[b],tuple(sorted((g[f],w) for f,w in W)),m) for g in G}:
                    if key not in seen:seen.add(key);pack(*key)
        elif V==0:
            # At fixed a, raising any heights subtracts an effective
            # divisor. Two nef divisors ordered this way have ordered
            # volumes by factoring the difference of fourth powers.
            # Certify nefness exactly before using the dominance cut.
            verified=True
            for (p,b),gs in I.items():
                if not gs:continue
                ats=[g for g in gs if rk[g]==rk[p]+1]
                M=np.array([[sub(a,g) for a in ats] for g in gs],dtype=int)
                ds=np.array([z[g]-z[p] for g in gs])
                res=linprog(np.zeros(len(ats)),A_ub=-M,b_ub=-ds,A_eq=[np.ones(len(ats))],b_eq=[z[b]-z[p]],bounds=(0,None),method="highs")
                if not res.success:verified=False;break
                w=[Fraction(float(v)).limit_denominator(10000) for v in res.x]
                assert min(w)>=0 and sum(w)==z[b]-z[p] and all(sum(v for v,a in zip(w,ats) if sub(a,g))>=z[g]-z[p] for g in gs)
            assert verified
            for g in G:add([-Z(g[f],z[f]) for f in L+R+H if z[f]>lo[f]])
            cnt["exact nef zero volume"]+=1
        else:
            state="needs certificate";ex=(q,V,[(f,z[f]) for f in fl if z[f]]);break
    print("l,u",l,u,state,"fractional inequalities",len(seen),"counts",dict(cnt),"remaining candidate",ex,
          "seconds",round(monotonic()-start,1),flush=True)
    total.cache_clear();sol.delete()
for l,u in ((3,12),(3,24),(3,48),(3,132),(129,6),(129,10)):test(l,u,43)
```
