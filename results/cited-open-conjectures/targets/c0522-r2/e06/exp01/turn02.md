```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

V = tuple(range(20))
E = list(combinations(V, 2))
def edge(i,j): return (i,j) if i<j else (j,i)
bit = {e:1<<n for n,e in enumerate(E)}
var = {e:n+1 for n,e in enumerate(E)}
def cross(A,B): return {edge(i,j) for i in A for j in B}
roots = [(0,3),(1,10)]
seed = ((cross([0,1,2], range(3,10))-{roots[0]}) |
        (cross([0,1,11,12,13],[4,5,6,7,10])-{roots[1]}))
def ok(H):
    N = [{j for j in V if i!=j and edge(i,j) in H} for i in V]
    return (not any(e in H for e in roots) and max(map(len,N))<=7
            and all(len(N[i]&N[j])<=1 for i,j in roots))
ban = {e for e in E if e not in seed and not ok(seed|{e})}
flex = set(E)-seed-ban
reqbit = {e:bit[e] if e in flex else 0 for e in E}
allowed = [set(j for j in V if i!=j and edge(i,j) not in ban) for i in V]
inc = [sum(bit[e] for e in flex if i in e) for i in V]
cap = [7-sum(i in e for e in seed) for i in V]
pool = IDPool(start_from=191)
sol = Solver(name='g4')
def clause(*ls): sol.add_clause(list(ls))
for e in seed: clause(var[e])
for e in ban: clause(-var[e])
for i in V:
    ls = [var[e] for e in sorted(flex) if i in e]
    if cap[i]<len(ls):
        sol.append_formula(CardEnc.atmost(ls,cap[i],vpool=pool,encoding=EncType.seqcounter).clauses)
for i,j in roots:
    for s,t in combinations(set(V)-{i,j},2):
        clause(*[-var[edge(a,b)] for a,b in product([i,j],[s,t])])

# A fixed partial H requirement has a feasible completion for the local caps
# iff its union with the seed already satisfies them.
common_checks = []
for i,j in roots:
    both = [(reqbit[edge(i,t)],reqbit[edge(j,t)]) for t in V
            if t not in (i,j) and t in allowed[i] and t in allowed[j]]
    common_checks.append([a|b for a,b in both])
def possible(bits):
    return (all((bits&z).bit_count()<=c for z,c in zip(inc,cap))
            and all(sum((bits&m)==m for m in tests)<=1 for tests in common_checks))

@lru_cache(None)
def pm(A):
    if not A: return True
    i,*rest = A
    return any(edge(i,j) not in seed and pm(tuple(k for k in rest if k!=j))
               for j in rest)

def parts(n,k,lo=1):
    if k==0:
        if n==0: yield ()
        return
    for a in range(lo,n//k+1,2):
        for P in parts(n-a,k-1,a): yield (a,)+P

def split(A,sizes,last=()):
    if not sizes:
        if not A: yield ()
        return
    for C in combinations(A,sizes[0]):
        if last and len(last)==len(C) and C<=last: continue
        rem = tuple(a for a in A if a not in C)
        for tail in split(rem,sizes[1:],C):
            yield (C,)+tail

shapes = []
for u in range(5):
    m=10-u
    for P in parts(m,u+2):
        for a in sorted(set(P)):
            rem=list(P); rem.remove(a)
            for b in sorted(set(rem)):
                C=rem.copy(); C.remove(b)
                if max(m-a-1,m-b-1,*[m-c for c in C])<=7:
                    shapes.append((u,a,b,tuple(C)))

def patterns(i,j):
    # For an indispensable ij, remove a Tutte set of size u in a
    # deletion witness. Absorb any even components into odd ones. There
    # are exactly u+2 odd parts, since one restored edge allows a PM.
    # Enumerate ordered endpoint parts I,J and unordered other parts.
    # Outside I, every vertex except j must be an H-neighbor of i.
    opts=set()
    by_u=Counter()
    for u,a,b,C in shapes:
        m=10-u
        for others in combinations(sorted(allowed[i]-{j}),m-a-1):
            Q=(j,)+others
            domain=set(V)-{i}-set(Q)
            for z in Q: domain.intersection_update(allowed[z])
            if len(domain)<a-1: continue
            h0=sum(reqbit[edge(i,z)] for z in others)
            helpers=[]
            for z in sorted(domain):
                d=sum(reqbit[edge(z,w)] for w in Q)
                if possible(h0|d): helpers.append((z,d))
            if len(helpers)<a-1: continue
            lefts=[]
            for sub in combinations(helpers,a-1):
                I0=tuple(t for t,d in sub)
                if not pm(I0): continue
                d=h0
                for _,db in sub: d|=db
                if possible(d): lefts.append(d)
            if not lefts: continue
            for J0 in combinations(others,b-1):
                if not pm(J0): continue
                rest=tuple(z for z in others if z not in J0)
                for extra in split(rest,C):
                    if any(not any(pm(tuple(z for z in part if z!=t)) for t in part)
                           for part in extra): continue
                    groups=((j,)+J0,)+extra
                    es=[edge(s,t) for g,h in combinations(groups,2) for s,t in product(g,h)]
                    if any(e in ban for e in es): continue
                    d=sum(reqbit[e] for e in es)
                    for left in lefts:
                        full=d|left
                        if possible(full):
                            by_u[u]+=1
                            opts.add(full)
    return opts,by_u

selectors={}
def literal(m):
    if m not in selectors:
        z=selectors[m]=pool.id()
        r=m
        while r:
            b=r&-r; r-=b
            clause(-z,b.bit_length())
    return selectors[m]

def add_obligation(e):
    i,j=e
    opts,by_u=patterns(i,j)
    # A superset imposes a stronger H condition; ignoring it doesn't
    # change the disjunction. Skip this optimization for huge lists.
    keep=[]
    if len(opts)<14000:
        for m in sorted(opts,key=int.bit_count):
            if not any((s&m)==s for s in keep): keep.append(m)
    else:
        keep=list(opts)
    gate=pool.id()
    clause(-gate,var[edge(i,j)],*[literal(m) for m in keep])
    return gate,by_u,len(opts),len(keep)

obligations=[(0,1),(1,2),(1,11),(0,11),(1,14),(0,14)]
obligations += [(i,j) for j in (12,13,15,16,17,18,19) for i in (0,1)]
obligations += [(0,2),(0,3),(1,10)]
gates={}
start=monotonic()
for e in obligations:
    g,counts,n,kept=add_obligation(e)
    gates[g]=e
    sol.conf_budget(180000)
    ans=sol.solve_limited(assumptions=list(gates))
    print("edge",e,"barriers by u",dict(sorted(counts.items())),
          "distinct/minimal requirements",n,kept,"joint SAT",ans,
          "elapsed",round(monotonic()-start,1),flush=True)
    if ans is False:
        core=sol.get_core()
        for z in list(core):
            trial=[t for t in core if t!=z]
            sol.conf_budget(180000)
            if sol.solve_limited(assumptions=trial) is False: core=trial
        print("Verified incompatible edge obligations:",[gates[t] for t in core],flush=True)
        break
sol.delete()
```
