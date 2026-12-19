```python
from itertools import combinations
from functools import lru_cache
from heapq import heappush, heappop
from time import monotonic
from pysat.solvers import Solver

def edge(u,v):
    u,v=sorted((u,v))
    return 6*(v-u-1)+u%6
square={edge(1,2):1,edge(2,3):1,edge(1,3):2}

@lru_cache(None)
def automaton(k):
    colors=[sum(1<<j for j in c) for c in combinations(range(2*k+1),k)]
    a=colors[0]
    def sig(a,b,c):
        return ((a&b).bit_count(),(a&c).bit_count(),(b&c).bit_count(),(a&b&c).bit_count())
    reps={sig(a,b,c):(a,b,c) for b in colors for c in colors}
    ids={p:j for j,p in enumerate(reps)}
    starts=[ids[p] for p in reps if p[0]==p[2]==0 and p[1]>=k-1]
    trans=[sorted({((a&d).bit_count(),(b&d).bit_count(),(c&d).bit_count(),
                    ids[sig(b,c,d)]) for d in colors}) for a,b,c in reps.values()]
    return starts,trans

@lru_cache(None)
def compositions(total,n):
    return [tuple(b-a for a,b in zip((0,)+s,s+(total,)))
            for s in combinations(range(1,total),n-1)]

def check(k,m,deadline):
    # m=0 means diagonal. For odd cycles of <=2k+1 base edges, the
    # shorter arc between the minimum and maximum has <=k edges, so a
    # witness fits within span 3k. For m>=ceil((3k+3)/6) the open chain
    # contains every translated short odd obstruction of the infinite one.
    t0=monotonic()
    N=2*k
    end=6*m+2 if m else 5+3*k
    steps=6*m-1 if m else 6
    init,arcs=automaton(k)
    S=Solver(name="glucose4")
    def L(e,n): return e*N+n
    def th(e,n): return (18+e)*N+n
    def bad(e,r): return 36*N+e*(k+1)+r+1
    def R(layer,p,run): return 36*N+18*(k+1)+1+((steps+1)*run+layer)*len(arcs)+p
    for e in range(18):
        vs=[L(e,n) for n in range(1,N+1)]
        S.add_clause(vs)
        for u,v in combinations(vs,2): S.add_clause([-u,-v])
        for n in range(1,N):
            us=[L(e,t) for t in range(n,0,-2)]
            for u in us: S.add_clause([-u,th(e,n)])
            S.add_clause([-th(e,n)]+us)
        for r in range(k+1):
            us=[th(e,n) for n in (2*r-1,2*(k-r)-2) if n>=1]
            for u in us: S.add_clause([-u,bad(e,r)])
            S.add_clause([-bad(e,r)]+us)
    for e,n in square.items(): S.add_clause([L(e,n)])
    for run,start in enumerate(init):
        if m:
            for u,v,w in {(u,v,w) for u,v,w,_ in arcs[start]}:
                S.add_clause([bad(edge(0,1),u),bad(edge(0,2),v),bad(edge(0,3),w),
                              R(0,start,run)])
        else:
            S.add_clause([R(0,start,run)])
        for j in range(steps):
            z=4+j
            a,b,c=(edge(z-d,z) for d in (3,2,1))
            for p,aa in enumerate(arcs):
                if j==0 and p!=start: continue
                for u,v,w,q in aa:
                    S.add_clause([-R(j,p,run),bad(a,u),bad(b,v),bad(c,w),R(j+1,q,run)])
        for p in (range(len(arcs)) if m else [start]):
            S.add_clause([-R(steps,p,run)])

    # A cycle W forbids every same-parity downward orthant obtained by
    # distributing exactly 2k+1 among its edges. This includes all odd
    # totals <=2k+1 (pad one coordinate by an even amount).
    known=set()
    def forbid(W):
        W=tuple(sorted(W))
        if W in known: return
        known.add(W)
        for ns in compositions(2*k+1,len(W)):
            ts={}
            for e,n in zip(W,ns):
                if e in square:
                    if square[e]>n or (square[e]-n)%2: break
                elif e in ts and (n-ts[e])%2: break
                else: ts[e]=min(n,ts.get(e,n))
            else:
                S.add_clause([-th(e,n) for e,n in ts.items()])
    def dfs(s,path):
        v=path[-1]
        if len(path)>=3 and v-s<=3 and path[1]<v:
            forbid([edge(i,j) for i,j in zip(path,path[1:]+[s])])
        if len(path)<5:
            for u in range(max(s+1,v-3),min(end,v+3)+1):
                if u not in path: dfs(s,path+[u])
    for s in range(6): dfs(s,[s])

    # Exact separation on an integer length model by shortest odd closed
    # walk. Strip its tail to obtain a short simple odd cycle.
    def violations(lens):
        out=set()
        for s in range(6):
            H=[(0,s,(s,))]
            seen=set()
            while H:
                d,v,path=heappop(H)
                if (v,d%2) in seen: continue
                seen.add((v,d%2))
                if v==s and d%2:
                    for j in range(3,len(path)):
                        for i in range(j-2):
                            if path[i]!=path[j] or len(set(path[i:j]))!=j-i: continue
                            w=tuple(sorted(edge(a,b) for a,b in zip(path[i:j],path[i+1:j+1])))
                            if sum(lens[e] for e in w)%2: out.add(w)
                    break
                for u in range(max(s,v-3),min(end,v+3)+1):
                    if v==u: continue
                    w=lens[edge(u,v)]
                    if w<N and d+w<=2*k+1 and (u,(d+w)%2) not in seen:
                        heappush(H,(d+w,u,path+(u,)))
        return out
    rounds=0
    while monotonic()<deadline:
        S.conf_budget(30000)
        ans=S.solve_limited()
        if ans is None: continue
        if not ans:
            print("UNSAT",k,"open m="+str(m) if m else "six-bag diagonal",
                  "states/arcs",len(arcs),sum(map(len,arcs)),"cycle words",len(known),
                  "refinements",rounds,"conflicts",S.accum_stats()["conflicts"],
                  "seconds",round(monotonic()-t0,2),flush=True)
            S.delete()
            return
        model=set(S.get_model())
        lens=tuple(next(n for n in range(1,N+1) if L(e,n) in model) for e in range(18))
        viol=violations(lens)
        if not viol:
            print("eligible integral failure; needs fractional LP",k,m,lens,flush=True)
            S.delete()
            return
        assert viol.isdisjoint(known)
        for W in viol: forbid(W)
        rounds+=1
    print("INCONCLUSIVE",k,m,rounds,S.accum_stats(),flush=True)
    S.delete()

global_start=monotonic()
for k in (4,5):
    for m in (0,1,2):
        check(k,m,min(monotonic()+40,global_start+255))
```
