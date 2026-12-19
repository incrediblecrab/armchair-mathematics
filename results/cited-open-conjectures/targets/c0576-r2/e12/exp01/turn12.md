```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer
from pysat.formula import IDPool

t0=monotonic()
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
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z:continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
def stab(S,G):return [g for g in G if {g[r] for r in S}==set(S)]
def canon(S,G):return min(tuple(sorted(g[s] for s in S)) for g in G)
levels=[{()}]
while levels[-1]:
    new=set()
    for S in levels[-1]:
        avail=set()
        for r in R:
            if r in S:continue
            if any(rk[r|s]<5 and (r&s).bit_count()!=2 for s in S):continue
            if any(rk[s|t]==5 for s,t in combinations([s for s in S if rk[r|s]==5],2)):continue
            W=S+(r,)
            ff={s&t for s,t in combinations(W,2) if rk[s|t]<5}
            if all(sub(l,s) or rk[l|s]==5 for l in ff for s in W):avail.add(r)
        G=stab(S,perms)
        while avail:
            r=min(avail);avail-={g[r] for g in G}
            new.add(canon(S+(r,),perms))
    levels.append(new)
branches=[]
for S in (S for lev in levels for S in sorted(lev)):
    G=stab(S,perms)
    edges=[(r,s) for r,s in combinations(S,2) if rk[r|s]<5]
    forced={r&s for r,s in edges}
    can4=[r for r in S if all(r not in e for e in edges)]
    y4sets=set(t for k in range(len(can4)+1) for t in combinations(can4,k))
    while y4sets:
        U=min(y4sets);y4sets-={tuple(sorted(g[r] for r in U)) for g in G}
        J=stab(U,G)
        Y={r:3+(r in U) for r in S}
        eligible=[l for l in L if all(sub(l,r) or rk[l|r]==5 for r in S)]
        def compatible(l,t):return not l&t or l|t in U
        if not all(compatible(l,t) for l,t in combinations(forced,2)):continue
        eligible=[l for l in eligible if l not in forced and all(compatible(l,t) for t in forced)]
        sets=set()
        def visit(T,rest):
            sets.add(tuple(sorted(T)))
            for j,l in enumerate(rest):visit(T+(l,),[u for u in rest[j+1:] if compatible(l,u)])
        visit(tuple(forced),eligible)
        while sets:
            T=min(sets); orbit={tuple(sorted(g[t] for t in T)) for g in J};sets-=orbit
            b={h:max([0]+[Y[r] for r in S if sub(r,h)]+[
                2+sum(Y[r]-2 for r in S if sub(l,r) and sub(r,h)) for l in T if sub(l,h)]
                +[4 for l,t in combinations(T,2) if sub(l|t,h)]) for h in H}
            if max(b.values())>4:continue
            B=lambda t:t*(t-1)//2
            q0=35-sum(z==4 for z in b.values())
            wt={h:-1 for h in H if b[h]<4}
            for r,y in Y.items():
                hh=[h for h in H if sub(r,h)]
                q0+=-4+sum(b[h]-3 for h in hh)
                if y==4:q0+=3*(-3+sum(b[h]-4 for h in hh))
                for h in hh:
                    if h in wt:wt[h]+=1
            for l in T:
                above=[r for r in S if sub(l,r)]
                q0-=B(-4+sum(Y[r]-2 for r in above))
                for h in H:
                    if not sub(l,h):continue
                    k=2+sum(Y[r]-2 for r in above if sub(r,h))
                    q0+=B(b[h]-k)
                    if h in wt:wt[h]+=B(4-k)-B(b[h]-k)
            branches.append((S,U,T,b,q0,wt,len(perms)*len(orbit)//len(J)))
assert len(branches)==1786
sol=Solver(name="g4");pool=IDPool()
one=pool.id();sol.add_clause([one])
def add(seq):
    a=set(seq)
    if one in a or any(-i in a for i in a):return
    a.discard(-one);sol.add_clause(list(a))
up={f:0 if rk[f]<=1 else 8 if f==E else 2 if rk[f]==2 else 4 for f in fl}
def Z(f,k):
    if k<=0:return one
    if k>up[f]:return -one
    if f==E:return one
    return pool.id((f,k))
for f in fl:
    for k in range(2,up[f]+1):add([-Z(f,k),Z(f,k-1)])
add([Z(l,1) for l in L]);add([Z(h,4) for h in H])
@lru_cache(None)
def total(lits):
    if not lits:return ()
    if len(lits)==1:return lits
    t=ITotalizer(lits=list(lits),ubound=len(lits),top_id=pool.top)
    pool.top=t.top_id;sol.append_formula(t.cnf.clauses)
    res=tuple(t.rhs);t.delete();return res
def pack(p,b,S):
    # This inequality is conditional only on the two endpoint heights.
    lits=tuple(sorted(Z(g,k) for g in S for k in range(1,up[g]+1)))
    if not lits:return
    for u in range(up[p]+1):
        for v in ([8] if b==E else range(u,up[b]+1)):
            bound=v+(len(S)-1)*u
            if bound<len(lits):add([Z(p,u+1),Z(b,v+1),-total(lits)[bound]])
for f in fl:
    for g in fl:
        if f==g or not sub(f,g):continue
        for k in range(1,up[f]+1):add([-Z(f,k),Z(g,k)])
# Enumerate all maximal disjoint collections in every interval. Adding
# a missing atom cannot weaken the packing test because z_atom >= z_p.
packrows=0
for p,b in combinations(fl,2):
    if not sub(p,b) or rk[b]-rk[p]<2:continue
    gs=[g for g in fl if g!=p and g!=b and sub(p,g) and sub(g,b)]
    atoms=[g for g in gs if rk[g]==rk[p]+1]
    aa=set(atoms)
    def partitions(A,chosen):
        global packrows
        if not A:
            if len(chosen)<2:return
            # zero-height points do not change the sum for p=empty.
            S=tuple(g for g in chosen if up[g]>0)
            if len(S)>1:
                pack(p,b,S);packrows+=1
            return
        a=min(A)
        for g in gs:
            if not sub(a,g):continue
            x={t for t in atoms if sub(t,g)}
            if x<=A:partitions(A-x,chosen+[g])
    partitions(aa,[])
# Fractional packing from a singleton: five or seven height-four
# hyperplanes cannot be covered if multiplicity is strictly below k/2.
for p in P:
    h4=[h for h in H if sub(p,h) and h.bit_count()==4]
    for k in (3,5,7):
        for W in combinations(h4,k):
            if all(2*sum(bool(h&q) for h in W)<k for q in P if q!=p):
                add([-Z(h,4) for h in W])
print("h=4 max line<=2; partition tests",packrows,"variables",pool.top,
      "SAT clauses",sol.nof_clauses(),"setup seconds",round(monotonic()-t0,1),flush=True)

cnt=Counter();examples={};surv=Counter()
for i,(S,U,T,b,q0,wt,size) in enumerate(branches):
    if monotonic()-t0>272:break
    ass=[Z(l,2) if l in T else -Z(l,2) for l in L]
    for r in R:
        if r not in S:ass.append(-Z(r,3))
        else:ass.extend([Z(r,3),Z(r,4) if r in U else -Z(r,4)])
    ass.extend(Z(h,k) for h,k in b.items() if k)
    lits=tuple(sorted((Z(h,4) if w>0 else -Z(h,4)) for h,w in wt.items() for _ in range(abs(w))))
    k=-1-q0-sum(min(w,0) for w in wt.values())
    if k<0:ans=False
    else:
        if k<len(lits):ass.append(-total(lits)[k])
        sol.conf_budget(3000)
        ans=sol.solve_limited(assumptions=ass)
    state={False:"UNSAT",True:"survives",None:"budget"}[ans]
    cnt[state,0]+=1;cnt[state,1]+=size
    if ans:
        surv[len(S),len(U),len(T)]+=1
        if len(examples)<4 and len(S) not in examples:
            m=set(sol.get_model())
            examples[len(S)]=(S,U,T,tuple(h for h in H if Z(h,4) in m),q0+sum(w for h,w in wt.items() if Z(h,4) in m))
    if (i+1)%300==0:print("processed",i+1,dict(cnt),round(monotonic()-t0,1),flush=True)
print("final counts",dict(cnt),"remaining",len(branches)-sum(v for (s,k),v in cnt.items() if k==0),
      "survivor strata",dict(sorted(surv.items())),"examples",examples,flush=True)
```
