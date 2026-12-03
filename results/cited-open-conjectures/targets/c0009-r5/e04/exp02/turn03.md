```python
from itertools import combinations
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

n = 21
pairs = list(combinations(range(n), 2))
m = len(pairs)
E = np.zeros((n, n), dtype=np.int16)
for e, (i, j) in enumerate(pairs, 1):
    E[i,j] = E[j,i] = e
S = np.array(list(combinations(range(n), 7)), dtype=np.int16)
Q = np.array(list(combinations(range(n), 4)), dtype=np.int16)
p = np.array([0,6,1,5,2,4,3])
orders = (p, 6-p)
P = np.stack([E[S[:,o[:-1]], S[:,o[1:]]] for o in orders])
C = E[Q,Q[:,[1,2,3,0]]]
K = np.stack([E[Q[:,i],Q[:,j]] for i,j in combinations(range(4),2)], axis=1)

# Any successful thinning F is itself a Table-10 seed. Around each vertex
# v, list its blue neighbors cyclically starting just after v. No neighbor
# can have blue edges to both an earlier and a later neighbor in this list:
# the three neighbors and v would give a blue monotone C4 (cyclic boundary).
# Thus the neighbors split into two red cliques, each of size <=6.
# It suffices to regenerate seeds of maximum blue degree <=12.
cnf = (-K).tolist()
A = {}
top = m
for w in range(2,n+1):
    for i in range(n-w+1):
        j = i+w-1
        for h in (0,1):
            si,sj = (i,j-1) if h == 0 else (i+1,j)
            oi,oj = (i+1,j) if h == 0 else (i,j-1)
            for t in range(2,min(w,7)+1):
                out = []
                if t < 7:
                    top += 1
                    A[h,i,j,t] = top
                    out = [top]
                    if t > 2:
                        cnf.append([-top,A[h,i,j,t-1]])
                if (h,si,sj,t) in A:
                    cnf.append([-A[h,si,sj,t]]+out)
                prev = [] if t == 2 else [-A[1-h,oi,oj,t-1]]
                cnf.append([int(E[i,j])]+prev+out)

def bound(lits,k,clauses):
    global top
    c = CardEnc.atmost(lits=list(map(int,lits)),bound=k,top_id=top,
                       encoding=EncType.seqcounter)
    top = c.nv
    clauses.extend(c.clauses)

for i in range(n):
    bound(E[i,E[i] != 0],12,cnf)

# Stronger necessary seed restriction. In F, all common blue neighbors of
# a pair i<j lie on just one open arc between i and j, or opposite common
# neighbors form a blue C4. Orient a blue ij from j to i if common neighbors
# lie inside (i,j), from i to j if outside, arbitrarily if there are none.
# Each blue triangle i<j<k must then be directed i->j->k->i.
# In- and out-neighbors are consequently red cliques, so both counts <=6.
# The converse is not assumed: these constraints still permit induced C4s.
orientation = []
D = np.zeros((n,n),dtype=int)
for e,(i,j) in enumerate(pairs,1):
    D[i,j],D[j,i] = top+1,top+2
    top += 2
    x,y = int(D[i,j]),int(D[j,i])
    orientation.extend([[-e,x,y],[-x,e],[-y,e],[-x,-y]])
for i,j,k in combinations(range(n),3):
    for u,v,w in [(i,j,k),(j,k,i),(k,i,j)]:
        orientation.append([-int(D[v,u]),-int(E[u,w]),-int(E[v,w])])
for i in range(n):
    bound(D[i,D[i] != 0],6,orientation)
    bound(D[D[:,i] != 0,i],6,orientation)

def lex(B):
    return ''.join('1' if x else '0' for x in B[1:])

def independent(B):
    blue = {ij for e,ij in enumerate(pairs,1) if B[e]}
    def edge(x,y):
        return (min(x,y),max(x,y)) in blue
    r = [0,0]
    for s in combinations(range(n),7):
        for h,o in enumerate(orders):
            walk = [s[t] for t in o]
            r[h] += not any(edge(i,j) for i,j in zip(walk,walk[1:]))
    return (*r,sum(edge(i,j) and edge(j,k) and edge(k,l) and edge(i,l)
                   for i,j,k,l in combinations(range(n),4)))

def thin(B):
    pb = B[P]
    counts = pb.sum(axis=2)
    cy = B[C].all(axis=1)
    assert not (counts == 0).any() and not B[K].all(axis=1).any()
    protected = np.zeros(m+1,dtype=bool)
    protected[P[pb & (counts == 1)[:,:,None]]] = True
    blocked = cy & protected[C].all(axis=1)
    idx = np.flatnonzero(blocked)
    print("seed (blue, max degree, cycles, protected cycles):",
          int(B.sum()),int(B[E].sum(axis=1).max()),int(cy.sum()),len(idx),flush=True)
    if len(idx):
        return None,idx
    active = np.unique(C[cy])
    d = np.zeros(m+1,dtype=np.int16)
    d[active] = np.arange(1,len(active)+1)
    keep = ~((d[P] == 0) & pb).any(axis=2)
    neg = np.unique(np.sort(np.where(pb,-d[P],0)[keep],axis=1),axis=0)
    with Solver(name='g4',bootstrap_with=d[C[cy]].tolist()) as sub:
        for row in neg:
            sub.add_clause(row[row != 0].tolist())
        if not sub.solve():
            return None,idx
        deleted = {x for x in sub.get_model() if x > 0}
        return np.array([b and int(v) not in deleted for b,v in zip(B,d)]),idx

start = monotonic()
seen = set()
with Solver(name='cadical195',bootstrap_with=cnf) as sol:
    done = False
    for stage,deadline in [('degree <=12',65),('oriented triangles',260)]:
        if stage == 'oriented triangles':
            sol.append_formula(orientation)
        print("stage:",stage,"vars/clauses:",sol.nof_vars(),sol.nof_clauses(),flush=True)
        tested = 0
        while monotonic()-start < deadline:
            sol.conf_budget(4000)
            res = sol.solve_limited()
            if res is None:
                continue
            if res is False:
                print("UNSAT: no successful thinning of ANY Table-10 seed;"
                      " any successful final coloring would itself remain eligible.",
                      "elapsed:",round(monotonic()-start,1),flush=True)
                done = True
                break
            pos = {e for e in sol.get_model() if 1 <= e <= m}
            B = np.array([e in pos for e in range(m+1)])
            assert lex(B) not in seen
            seen.add(lex(B))
            tested += 1
            if tested == 1:
                print("first seed in stage:",lex(B),flush=True)
            F,blocked = thin(B)
            if F is not None:
                check = independent(F)
                print("seed:",lex(B),"thinned:",lex(F),"independent:",check,flush=True)
                assert check == (0,0,0)
                done = True
                break
            if len(blocked):
                # These seed cuts can skip strict supergraphs, but never a
                # successful final coloring F, which contains no blue cycle.
                for row in C[blocked]:
                    sol.add_clause((-row).tolist())
            else:
                sol.add_clause((np.flatnonzero(~B[1:])+1).tolist())
            if stage == 'degree <=12':
                break
        print("stage seeds:",tested,"total conflicts:",sol.accum_stats()['conflicts'],
              "elapsed:",round(monotonic()-start,1),flush=True)
        if done:
            break
    if not done:
        print("No global decision before cutoff; unresolved seeds are not excluded.")
```
