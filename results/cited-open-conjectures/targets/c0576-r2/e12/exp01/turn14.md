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
def sub(x,y): return x&y==x
def primal(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1:v|={w^i for w in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+primal(E^s)-3 for s in range(256)]
fl=[f for f in range(256) if all(rk[f]<rk[f|1<<i] for i in range(8) if not f>>i&1)]
P,L,R,H=[[f for f in fl if rk[f]==k] for k in range(1,5)]
I={(p,b):[g for g in fl if p!=g!=b and sub(p,g) and sub(g,b)] for p,b in combinations(fl,2) if sub(p,b)}
tri=[t for t in combinations(R,3) if all(rk[x|y]==5 for x,y in combinations(t,2))]
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z:continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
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
def choose(n,k):return comb(n,k) if n>=k else 0

def test(B):
    t0=monotonic()
    hh={r:[h for h in H if sub(r,h)] for r in R}
    internal=[r for r in R if sub(r,B)]
    ext=[r for r in R if not sub(r,B) and rk[r&B]==2]
    # At h=6 and binary lines, all hyperplanes outside the internal
    # rank-three stars have height <=3. The other external rank-three
    # flats have height <=2. Both kinds give exactly zero Euler terms.
    up={f:0 if rk[f]<=1 else 1 if rk[f]==2 else 6 for f in fl}
    up[E]=8
    for f in R+H:
        if not sub(f,B):up[f]=min(6,2+up[f&B])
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
    def total(lits):
        if len(lits)<=1:return lits
        t=ITotalizer(lits=list(lits),ubound=len(lits),top_id=pool.top)
        pool.top=t.top_id;sol.append_formula(t.cnf.clauses)
        res=tuple(t.rhs);t.delete();return res
    def atmost(ls,k,cond=()):
        ls=tuple(sorted(x for x in ls if x!=-one))
        k-=ls.count(one);ls=tuple(x for x in ls if x!=one)
        if k<0:add(cond)
        elif k<len(ls):add([*cond,-total(ls)[k]])
    for (p,b),gs in I.items():
        if rk[b]==rk[p]+1:
            for k in range(1,up[p]+1):add([-Z(p,k),Z(b,k)])
    for f in L+R+H:
        for k in range(2,up[f]+1):add([-Z(f,k),Z(f,k-1)])
        if not sub(f,B):
            for k in range(3,up[f]+1):add([-Z(f,k),Z(B&f,k-2)])
    add([Z(l,1) for l in L])
    for T in tri:add([-Z(r,3) for r in T])
    # The 952 curve cuts are automatic except possibly line + spanning triple.
    for l in L:
        for r in R:
            if rk[l|r]==5:
                for k in range(1,up[l]+1):add([-Z(l,k),-Z(r,8-k)])
    for p,b,S in parts:
        ls=tuple(sorted(Z(g,k) for g in S for k in range(1,up[g]+1)))
        for u in range(up[p]+1):
            for v in ([8] if b==E else [6] if b==B else range(u,up[b]+1)):
                atmost(ls,v+(len(S)-1)*u,(Z(p,u+1),Z(b,v+1)))
    # Exact negative Euler score in this slice equals
    # -Q=-20 + sum_{r in B}[C(y,3)+C(y,2)*1[max(b_h-y)=2]]
    #       + sum_{external r:y=3}[4-sum_{h>=r}(b_h-3)].
    # This follows by binomial convolution over all h != B containing
    # each internal r. Such h has b_h=y+t_h with sum t_h<=2.
    # Cap the external contributions below at zero for an upper bound.
    reward=[]
    for r in internal:
        for j in range(3,7):reward.extend([Z(r,j)]*comb(j-1,2))
        t=pool.id()
        for j in range(0,7):
            add([-t,-Z(r,j)]+[Z(h,j+2) for h in hh[r] if h!=B])
        for j in range(2,5):
            s=pool.id();add([-s,t]);add([-s,Z(r,j)])
            reward.extend([s]*(j-1))
    for r in ext:
        ls=[Z(h,k) for h in hh[r] for k in range(4,up[h]+1)]
        for j in range(1,5):
            s=pool.id();add([-s,Z(r,3)])
            atmost(ls,4-j,(-s,));reward.append(s)
    atmost([-s for s in reward],len(reward)-21)
    # Condition on the maximum internal rank-three height, splitting
    # further on its stabilizer orbit. This is a covering, not a
    # disjoint count of divisor classes.
    G=[g for g in perms if g[B]==B]
    orbs=[];todo=set(internal)
    while todo:
        r=min(todo);O={g[r] for g in G};todo-=O;orbs.append((r,len(O)))
    print("B",B,"H orbit",len({g[B] for g in perms}),"internal R orbits",orbs,
          "possible external heavy",len(ext),"CNF",pool.top,sol.nof_clauses(),flush=True)
    stats=Counter();first=None
    for y in range(6,-1,-1):
        for r,sz in orbs if y else [(internal[0],1)]:
            if monotonic()-t0>86:stats["not started"]+=1;continue
            ass=[-Z(s,y+1) for s in internal]+[Z(r,y)]
            sol.conf_budget(18000)
            sat=sol.solve_limited(assumptions=ass)
            stats[str(sat)]+=1
            if sat and first is None:
                m=set(sol.get_model())
                z={f:sum(Z(f,k) in m for k in range(1,up[f]+1)) for f in fl}
                exact=20-sum(choose(z[s],3)+choose(z[s],2)*any(z[h]==z[s]+2 for h in hh[s] if h!=B)
                              for s in internal)-sum(4-sum(z[h]-3 for h in hh[s]) for s in ext if z[s]==3)
                original=35-sum(choose(z[h],4) for h in H)
                for s in R:
                    for k in range(3,z[s]+1):
                        original+=comb(k-1,2)*(k-7+sum(z[h]-k for h in hh[s]))
                assert original==exact
                first=(y,r,exact,[(s,z[s]) for s in L+R+H if z[s]])
            print(" y,r,status",y,r,sat,round(monotonic()-t0,1),flush=True)
    print("result",B,dict(stats),"first surviving relaxation",first,flush=True)
    sol.delete()
for B in (135,15,158):test(B)
```
