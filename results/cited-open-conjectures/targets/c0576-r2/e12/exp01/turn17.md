```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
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
        for g,C in choices.items():
            if a in C and C<=A:partition(A-C,W+(g,))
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
def test(h,l,c,u,d,secs):
    start=monotonic()
    lo={f:0 for f in fl};hi={f:0 if rk[f]<2 else min(c,h-c) if f in L else h for f in fl}
    lo[E]=hi[E]=8;lo[l]=hi[l]=c;lo[u]=hi[u]=d
    # c+d=h forces every hyperplane containing the two marked lines to
    # be maximal. Even when the lines meet, their intersection is a point.
    for f in R+H:
        if sub(l|u,f):lo[f]=h
    B=next(b for b in H if sub(l|u,b))
    def propagate():
        for (p,b),gs in I.items():
            lo[b]=max(lo[b],lo[p]);hi[p]=min(hi[p],hi[b])
        for p,b,S in parts:
            t=len(S)-1;a=sum(lo[f] for f in S)
            lo[b]=max(lo[b],a-t*hi[p]);lo[p]=max(lo[p],-((hi[b]-a)//t))
            v=hi[b]+t*hi[p]-a
            for f in S:hi[f]=min(hi[f],lo[f]+v)
        for r in R:
            for t in L:
                if rk[r|t]==5:
                    hi[r]=min(hi[r],7-lo[t]);hi[t]=min(hi[t],7-lo[r])
        for t in tri:
            for i in range(3):
                if min(lo[t[(i+1)%3]],lo[t[(i+2)%3]])>=3:hi[t[i]]=min(hi[t[i]],2)
    for _ in range(30):
        old=(lo.copy(),hi.copy());propagate()
        if any(lo[f]>hi[f] for f in fl):return "bounds UNSAT",0,None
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
    for t in tri:add([-Z(f,3) for f in t])
    for t in L:
        for r in R:
            if rk[r|t]==5:
                for k in range(1,hi[t]+1):add([-Z(t,k),-Z(r,8-k)])
    for ts in combinations(L,3):
        if all(not(x&y) for x,y in combinations(ts,2)):
            atmost([Z(t,k) for t in ts for k in range(1,hi[t]+1)],7)
    for p,b,S in parts:
        ls=tuple(Z(g,k) for g in S for k in range(1,hi[g]+1))
        for a in range(lo[p],hi[p]+1):
            for v in range(max(a,lo[b]),hi[b]+1):
                atmost(ls,v+(len(S)-1)*a,(Z(p,a+1),Z(b,v+1)))
    # Exact ungrouped Euler objective. The comparisons encoding rewards
    # and losses are one-sided only in the safe direction.
    score=Counter()
    def effect(w,cond,ls=(),low=None,high=None):
        if not w or -one in cond:return
        cond=tuple(sorted(set(t for t in cond if t!=one)))
        if any(-t in cond for t in cond):return
        ls=tuple(sorted(x for x in ls if x not in (-one,one)))
        if low is not None and low>len(ls) or high is not None and high<0:return
        if low is not None and low<=0:low=None
        if high is not None and high>=len(ls):high=None
        if not cond and low is high is None:score[one]+=w;return
        if len(cond)==1 and low is high is None:score[cond[0]]+=w;return
        # First use implications for linear inequalities in both signs.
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
        if len(tests)==1:a=tests[0]
        else:
            a=pool.id()
            if w>0:
                for t in tests:add([-a,t])
            else:add([a]+[-t for t in tests])
        score[a]+=w
    def group_sum(fs,k):
        ls=[Z(f,j) for f in fs for j in range(k+1,hi[f]+1)]
        return ls.count(one),tuple(x for x in ls if x not in (one,-one))
    # Given z_r=y, each hyperplane contributes z_h-y to the gap-two excess.
    for b in H:
        for j in range(4,hi[b]+1):effect(C(j-1,3),[Z(b,j)])
    for r in R:
        for y in range(max(3,lo[r]),hi[r]+1):
            cond=[Z(r,y),-Z(r,y+1)]
            k0,ls=group_sum(hh[r],y)
            const=sum(C(k-1,2)*(7-k-len(hh[r])*(y-k)) for k in range(3,y+1))
            effect(const-k0*C(y,3),cond)
            for x in ls:effect(-C(y,3),cond+[x])
    for t in L:
        for k in range(2,hi[t]+1):
            cond=[Z(t,k)]
            a,ls=group_sum(rs[t],k)
            v=k-6+a
            effect((k-1)*BB(v),cond)
            for j in range(1,len(ls)+1):
                effect((k-1)*(v+j-1),cond,ls,low=j)
            for b in hs[t]:
                a,ls=group_sum([r for r in rs[t] if sub(r,b)],k)
                for v in range(max(k,lo[b]),hi[b]+1):
                    tests=cond+[Z(b,v),-Z(b,v+1)]
                    w=v-k-a
                    # B(w-s) decomposes into nonnegative counts of tail
                    # events w-s>=j and w-s<=-j. This avoids cancellative
                    # auxiliary rewards on small hyperplane intersections.
                    for j in range(2,w+1):effect(-(k-1)*(j-1),tests,ls,high=w-j)
                    for j in range(1,len(ls)-w+1):effect(-(k-1)*j,tests,ls,low=w+j)
    # Normalize and obtain a branch-specific exact pseudo-Boolean threshold.
    const=score.pop(one,0)
    for a in list(score):
        if a<0:const+=score[a];score[-a]-=score.pop(a)
    for a,w in list(score.items()):
        if w<0:const+=w;score[-a]=-w;del score[a]
    ls=tuple(-a for a,w in score.items() for _ in range(w))
    atmost(ls,len(ls)+const-36)
    sol.conf_budget(3000);ans=sol.solve_limited()
    while ans is None and monotonic()-start<secs:
        sol.conf_budget(3000);ans=sol.solve_limited()
    ex=None
    if ans:
        m=set(sol.get_model())
        z={f:sum(Z(f,k) in m for k in range(1,hi[f]+1)) for f in fl}
        assert exact(z)<0,(l,u,z,exact(z))
        ex=(exact(z),tuple((f,z[f]) for f in L+R+H if z[f]))
    out=(str(ans),len(ls),ex)
    total.cache_clear();sol.delete()
    return out
start=monotonic()
for h,c,d in ((6,4,2),(5,3,2),(6,3,3)):
    todo={(l,u) for l in L for u in L if l!=u}
    hist=Counter();first=None
    while todo:
        l,u=min(todo);O={(g[l],g[u]) for g in perms}
        if c==d:O|={(u,l) for l,u in O}
        todo-=O
        if monotonic()-start>267:hist["unstarted"]+=1;continue
        state,n,ex=test(h,l,c,u,d,8)
        hist[state]+=1
        if ex and first is None:first=(l,u,ex)
        print(h,c,d,l,u,"orbit",len(O),state,"score length",n,"seconds",round(monotonic()-start,1),flush=True)
    print("summary",h,c,d,dict(hist),"first surviving negative",first,flush=True)
```
