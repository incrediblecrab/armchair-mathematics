```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer
from pysat.formula import IDPool

E=255
def sub(x,y): return x&y==x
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
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z:continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
def C(t,k):
    n=1
    for j in range(k):n=n*(t-j)//(j+1)
    return n

def test(l,h):
    t0=monotonic();c=4;G=[g for g in perms if g[l]==l]
    inside=[r for r in R if sub(l,r)];sh=[b for b in H if sub(l,b)]
    ext=[r for r in R if rk[l|r]==5];hh={r:[b for b in H if sub(r,b)] for r in R}
    up={f:0 if rk[f]<=1 else 1 if f in L else h for f in fl}
    up[E]=8;up[l]=4
    for r in R:
        if r not in inside:up[r]=3 if r in ext else h-c
    for b in H:
        if b not in sh:up[b]=4
    sol=Solver(name="g4");pool=IDPool()
    one=pool.id();sol.add_clause([one])
    def add(seq):
        a=set(seq)
        if one in a or any(-i in a for i in a):return
        a.discard(-one);sol.add_clause(list(a))
    def Z(f,k):
        if k<=0:return one
        if k>up[f]:return -one
        if f==E or f==l:return one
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
    add([Z(b,h) for b in sh])
    for p,b,S in parts:
        ls=tuple(Z(g,k) for g in S for k in range(1,up[g]+1))
        for u in ([4] if p==l else range(up[p]+1)):
            for v in ([8] if b==E else range(u,up[b]+1)):
                atmost(ls,v+(len(S)-1)*u,(Z(p,u+1),Z(b,v+1)))
    # Integer multiplicity tests on the empty and singleton intervals.
    for p in [0]+P:
        gs=[b for b in H if sub(p,b)]
        for T in combinations(gs,3):
            m=max(sum(bool(b&i) for b in T) for i in P if not i&p)
            if m>=2:continue
            atmost([Z(b,k) for b in T for k in range(1,up[b]+1)],8*m)
    SS=[()]+[(r,) for r in ext]+[T for T in combinations(ext,2) if rk[T[0]|T[1]]==5 and
        not any(all(rk[r|s]==5 for s in T) for r in inside)]
    todo=set(SS);reps=[]
    while todo:
        T=min(todo);O={tuple(sorted(g[r] for r in T)) for g in G};todo-=O
        reps.append((T,len(O),[g for g in G if tuple(sorted(g[r] for r in T))==T]))
    counts=Counter();first=None;budget=0;worst=0
    for T,os,J in reps:
        U={tuple((r,v) for r,v in zip(inside,u) if v) for u in product(range(h-c+1),repeat=6)
           if sum(u)<=8-c and all(sum(v for r,v in zip(inside,u) if sub(r,b))<=h-c for b in sh)}
        while U:
            u=min(U);O={tuple(sorted((g[r],v) for r,v in u)) for g in J};U-=O
            Y={r:c+dict(u).get(r,0) for r in inside};Y.update(dict.fromkeys(T,3))
            base={b:(c+sum(v for r,v in u if sub(r,b)) if b in sh else
                     3 if any(sub(r,b) for r in T) else 0) for b in H}
            def Q(bh):
                q=35-sum(C(v,4) for v in bh.values())
                for r,y in Y.items():
                    for k in range(3,y+1):q+=C(k-1,2)*(k-7+sum(bh[b]-k for b in hh[r]))
                for k in range(2,c+1):
                    q-=(k-1)*C(k-6+sum(Y[r]-k for r in inside),2)
                    q+=(k-1)*sum(C(bh[b]-k-sum(Y[r]-k for r in inside if sub(r,b)),2) for b in sh)
                return q
            # Every hyperplane term separates after fixing Y. Compute
            # successive exact differences without reevaluating other stars.
            q=Q(base);wl=[]
            for b in H:
                slope=sum(C(y,3) for r,y in Y.items() if sub(r,b))
                for j in range(base[b]+1,up[b]+1):
                    w=slope-C(j-1,3)
                    if b in sh:
                        w+=sum((k-1)*(j-1-k-sum(Y[r]-k for r in inside if sub(r,b))) for k in range(2,c+1))
                    wl.extend([(Z(b,j) if w>0 else -Z(b,j))]*abs(w))
                    if w<0:q+=w
            ass=[Z(r,Y[r]) for r in Y]+[-Z(r,Y[r]+1) for r in inside]+[-Z(r,3) for r in ext if r not in T]
            ass.extend(Z(b,j) for b,j in base.items() if j)
            lim=-1-q
            if lim<0:ans=False
            elif monotonic()-t0>60:ans=None
            else:
                if lim<len(wl):ass.append(-total(tuple(sorted(wl)))[lim])
                sol.conf_budget(3000);ans=sol.solve_limited(assumptions=ass)
            counts[str(ans),0]+=1;counts[str(ans),1]+=os*len(O)
            if ans and first is None:
                m=set(sol.get_model());z={f:sum(Z(f,k) in m for k in range(1,up[f]+1)) for f in fl}
                assert Q({b:z[b] for b in H})<0
                first=(T,u,Q({b:z[b] for b in H}),[(f,z[f]) for f in L+R+H if z[f]])
    print("h,line (height 4, all other lines <=1)",h,l,"orbits / labelled per fixed line",
          dict(counts),"first surviving relaxation",first,"seconds",round(monotonic()-t0,1),flush=True)
    total.cache_clear();sol.delete()
for h in (5,6):
    for l in (3,129):test(l,h)
```
