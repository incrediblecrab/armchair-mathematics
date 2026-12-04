```python
from itertools import combinations
from functools import lru_cache
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22
from time import monotonic

# m=10, sqrt(10)/2 <= r <= sqrt(10)-1. Relax throughout this interval:
# false sites have <=1 sensitive down, <=3 up, and <=1 up if one down.
# A minimal true row has <=4,2,0 sensitive up for width 1,2,3 respectively.
# G[u] = guards (sensitive zero positions) at row endpoint u.
# Every superset of row u avoiding G[u] is true: induct on the number
# added, using two true predecessors when at least two bits were added.
def test(ws):
    N=len(ws)
    rows=[]; owner=[]
    for u,w in enumerate(ws):
        rows.append(tuple(range(len(owner),len(owner)+w))); owner.extend([u]*w)
    pool=IDPool()
    with Minisat22() as s:
        def atmost(xs,k):
            if k>=len(xs): return
            s.append_formula(CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses)
        def OR(xs):
            xs=tuple(sorted(set(xs))); v=pool.id(('OR',xs))
            s.add_clause([-v,*xs])
            for x in xs: s.add_clause([v,-x])
            return v
        G={(u,i):pool.id(('guard',u,i)) for u in range(N)
           for i,t in enumerate(owner) if u!=t}
        def guards(u,inds):
            return [G[u,i] for i in inds if (u,i) in G]
        for u,w in enumerate(ws):
            atmost(guards(u,range(len(owner))),{1:4,2:2,3:0}[w])
        for i,t in enumerate(owner):
            # Minimize total width over all seeds at the same m,r:
            # if no guard blocks i, freeze it to 1 and shorten its row.
            if ws[t]>1:
                s.add_clause([G[u,i] for u in range(N) if u!=t])
            if ws[t]==2 and ws.count(1)==3:
                s.add_clause([G[u,i] for u in range(N) if ws[u]==1])
        hit={(u,v): OR(guards(u,rows[v])) for u in range(N) for v in range(N) if u!=v}
        for S in combinations(range(N),4):
            # If no cross-guards, all four row terms are monotone
            # certificates on their union. A maximal false site there
            # would have four sensitive up bits, one in each row.
            s.add_clause([hit[u,v] for u in S for v in S if u!=v])
        for (u,i),g in G.items():
            # In the sheet row[u]+i+A (A free, avoiding G[u]),
            # false sites have a sensitive down edge removing i.
            # Thus they form a down-set in A and have <=1 sensitive up.
            # A row v can force a true site at A=row[v]\{i} if its
            # own cone reaches the site and A avoids the guards of u.
            # Two such disjoint triggers are impossible by taking
            # a maximal false A inside their union. An empty trigger
            # already contradicts the guard at A=empty.
            blocked=[]
            for v in range(N):
                if u==v: continue
                A=[j for j in rows[v] if j!=i]
                lits=[hit[v,u], *guards(v,[i]), *guards(u,A)]
                b=OR(lits)
                if not A: s.add_clause([-g,b])
                blocked.append(b)
            for x,y in combinations(blocked,2): s.add_clause([-g,x,y])
        s.conf_budget(50000)
        ans=s.solve_limited()
        if ans:
            model={v for v in s.get_model() if v>0}
            return 'guard SAT', [''.join(str(owner[i]) for i in range(len(owner))
                     if G.get((u,i)) in model) for u in range(N)]
        return 'UNSAT' if ans is False else 'unknown'
T=monotonic()
for p in range(4):
    for t in range(11-p):
        q=10-p-t
        if 2*q+3*t>4*p+2*q or (p==3 and 2*q>4*p): continue
        print((p,q,t),test([1]*p+[2]*q+[3]*t),'elapsed',round(monotonic()-T,1),flush=True)
```
