```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def edge(i,j):
    i,j = sorted((i,j))
    return 6*(j-i-1)+i%6

square = {edge(1,2):1, edge(2,3):1, edge(1,3):2}
def signature(a,b,c):
    return tuple(x.bit_count() for x in (a&b,a&c,b&c,a&b&c))

@lru_cache(None)
def automaton(k):
    sets = [sum(1<<j for j in c) for c in combinations(range(2*k+1),k)]
    a = sets[0]
    reps = {signature(a,b,c):(a,b,c) for b in sets for c in sets}
    idx = {p:i for i,p in enumerate(reps)}
    starts = [idx[p] for p in reps if p[0]==p[2]==0 and p[1]>=k-1]
    assert len(starts)==2
    transitions = []
    for p,(a,b,c) in reps.items():
        transitions.append(sorted({
            ((a&d).bit_count(),(b&d).bit_count(),(c&d).bit_count(),
             idx[signature(b,c,d)]) for d in sets}))
    return starts,transitions

@lru_cache(None)
def compositions(total,n):
    return [tuple(b-a for a,b in zip((0,)+s,s+(total,)))
            for s in combinations(range(1,total),n-1)]

def check(k,finite):
    t0 = monotonic()
    N = 2*k  # class N denotes any length >=N
    starts,T = automaton(k)
    steps = 5 if finite else 6
    S = Solver(name="glucose4")
    def length(e,n):
        return e*N+n
    def bad(e,r):
        return 18*N+1+e*(k+1)+r
    for e in range(18):
        vs = [length(e,n) for n in range(1,N+1)]
        S.add_clause(vs)
        for u,v in combinations(vs,2):
            S.add_clause([-u,-v])
        for r in range(k+1):
            rejects = [length(e,n) for n in range(1,N+1)
                       if (r>n//2 if n%2 else r<k-n//2)]
            for u in rejects:
                S.add_clause([-u,bad(e,r)])
            S.add_clause([-bad(e,r)]+rejects)
    for e,n in square.items():
        S.add_clause([length(e,n)])

    # Enumerate exactly the short odd cycles of the open nine-terminal
    # chain, or of its infinite periodic extension, as appropriate.
    words = set()
    def dfs(path):
        s,v = path[0],path[-1]
        if len(path)>=3 and v-s<=3 and path[1]<v:
            words.add(tuple(sorted(edge(i,j) for i,j in zip(path,path[1:]+[s]))))
        if len(path)<2*k+1:
            for u in range(max(s+1,v-3),min(v+3,8 if finite else v+3)+1):
                if u not in path and u-s<=3*(2*k+2-len(path)-1):
                    dfs(path+[u])
    for s in range(6):
        dfs([s])
    forbidden = set()
    for w in words:
        for total in range(len(w)|1,2*k+2,2):
            for ns in compositions(total,len(w)):
                ass = dict(zip(w,ns))
                if any(ass[e]!=n for e,n in zip(w,ns)):
                    continue
                if any(e in square and square[e]!=n for e,n in ass.items()):
                    continue
                forbidden.add(tuple(sorted(-length(e,n) for e,n in ass.items()
                                           if e not in square)))
    for c in forbidden:
        S.add_clause(c)
    assert S.solve()

    # Each state is the FULL triple profile: single/pair/triple marginals
    # determine all eight trace counts by inclusion-exclusion. Each arc
    # is an integral 16-mass four-terminal bag. Reachability implications
    # force every feasible path; if none exists the reachable states alone
    # give a satisfying assignment.
    offset = 18*(N+k+1)+1
    def R(layer,p,run):
        return offset+(run*(steps+1)+layer)*len(T)+p
    for run,start in enumerate(starts):
        if finite:
            for u,v,w in {(u,v,w) for u,v,w,_ in T[start]}:
                S.add_clause([bad(edge(0,1),u),bad(edge(0,2),v),
                              bad(edge(0,3),w),R(0,start,run)])
        else:
            S.add_clause([R(0,start,run)])
        for j in range(steps):
            z = 4+j
            es = [edge(z-d,z) for d in (3,2,1)]
            for p,arcs in enumerate(T):
                if j==0 and p!=start:
                    continue
                for u,v,w,q in arcs:
                    S.add_clause([-R(j,p,run),bad(es[0],u),bad(es[1],v),
                                  bad(es[2],w),R(j+1,q,run)])
        for p in (range(len(T)) if finite else [start]):
            S.add_clause([-R(steps,p,run)])
    label = "open m=1" if finite else "six-bag diagonal"
    print("k",k,label,"states",len(T),"arcs",sum(map(len,T)),
          "odd exclusions",len(forbidden),"clauses",S.nof_clauses(),flush=True)
    S.conf_budget(60000)
    ans = S.solve_limited()
    print("existence of eligible template without integral witness:",ans,
          "conflicts",S.accum_stats()["conflicts"],"seconds",round(monotonic()-t0,2),
          flush=True)
    if ans:
        pos = set(S.get_model())
        print("template requiring fractional LP:",
              tuple(next(n for n in range(1,N+1) if length(e,n) in pos)
                    for e in range(18)),flush=True)
    S.delete()

for k in (2,3):
    for finite in (True,False):
        check(k,finite)
```
