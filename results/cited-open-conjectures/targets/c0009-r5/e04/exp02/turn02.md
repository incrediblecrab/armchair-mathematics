```python
from itertools import combinations
from time import monotonic
import numpy as np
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
C = E[Q, Q[:,[1,2,3,0]]]
K = np.stack([E[Q[:,i],Q[:,j]] for i,j in combinations(range(4),2)], axis=1)
assert P.shape == (2,116280,6) and C.shape == (5985,4)

# Regenerate distinct clique-avoidance seeds. A cut may skip other seeds
# only if it is necessary for a successful thinning of every such seed.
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

offset = top
# z[e] denotes an edge that must survive thinning. If five edges of an
# oriented path are seed-red, its sixth edge is mandatory in every thinning.
def bits(B):
    return ''.join('1' if x else '0' for x in B[1:])

def independent(B):
    F = {ij for e,ij in enumerate(pairs,1) if B[e]}
    def blue(i,j):
        return (min(i,j),max(i,j)) in F
    red = [0,0]
    for s in combinations(range(n),7):
        for h,o in enumerate(orders):
            walk = [s[t] for t in o]
            red[h] += not any(blue(i,j) for i,j in zip(walk,walk[1:]))
    cyc = sum(blue(i,j) and blue(j,k) and blue(k,l) and blue(i,l)
              for i,j,k,l in combinations(range(n),4))
    return (*red,cyc)

def thin_if_needed(B, pb, cy):
    active = np.unique(C[cy])
    d = np.zeros(m+1,dtype=np.int16)
    d[active] = np.arange(1,len(active)+1)
    keep = ~((d[P] == 0) & pb).any(axis=2)
    neg = np.unique(np.sort(np.where(pb,-d[P],0)[keep],axis=1),axis=0)
    with Solver(name='g4',bootstrap_with=d[C[cy]].tolist()) as sub:
        for row in neg:
            sub.add_clause(row[row != 0].tolist())
        if not sub.solve():
            return None
        deleted = {x for x in sub.get_model() if x > 0}
        return np.array([b and int(v) not in deleted for b,v in zip(B,d)])

initial = '000000110111001111110000000100011111111110101011111010011010111111001111011011111100111101100011111010011111111001111010100011101111100011101110111110100100011101110011101110111011100101101100101100001100000000'
assert len(initial) == m
B = np.array([False]+[c == '1' for c in initial])
rng = np.random.default_rng(47074)
seen_clauses = set()
seen_seeds = set()
stats = []
best = None
t0 = monotonic()
status = "time budget"
with Solver(name='cadical195',bootstrap_with=cnf) as solver:
    solver.append_formula((-(C+offset)).tolist())
    for e in range(1,m+1):
        solver.add_clause([-(offset+e),e])
    while monotonic()-t0 < 255:
        if stats:
            result = None
            while result is None and monotonic()-t0 < 255:
                solver.conf_budget(6000)
                result = solver.solve_limited()
            if result is None:
                break
            if result is False:
                status = "UNSAT: no clique-avoidance seed admits thinning"
                break
            model = {e for e in solver.get_model() if 1 <= e <= m}
            B = np.array([e in model for e in range(m+1)])
        key = bits(B)
        assert key not in seen_seeds
        seen_seeds.add(key)
        pb = B[P]
        ct = pb.sum(axis=2)
        cy = B[C].all(axis=1)
        assert not (ct == 0).any() and not B[K].all(axis=1).any()
        h,s = np.nonzero(ct == 1)
        rows = P[h,s]
        sole = rows[B[rows]]
        assert len(sole) == len(rows)
        protected = np.zeros(m+1,dtype=bool)
        protected[sole] = True
        blocked = cy & protected[C].all(axis=1)
        active = np.unique(C[cy])
        rec = (int(B.sum()),int(cy.sum()),len(active),int(protected[active].sum()),int(blocked.sum()))
        stats.append(rec)
        if best is None or rec[-1] < best[0][-1]:
            best = (rec,key)
        if len(stats) <= 8 or len(stats)%20 == 0:
            print("seed",len(stats),"(blue,C4,active,protected active,blocked C4)",rec,
                  "elapsed",round(monotonic()-t0,1),flush=True)
        if not blocked.any():
            F = thin_if_needed(B,pb,cy)
            if F is not None:
                print("seed:",key,"thinning:",bits(F),"independent counts:",independent(F),flush=True)
                assert independent(F) == (0,0,0)
                status = "COUNTEREXAMPLE"
                break
            # Every seed contained in this seed also fails the deletion SAT.
            solver.add_clause(np.flatnonzero(~B[1:]).astype(int).__add__(1).tolist())
            continue

        # Exact five-clause UNSAT certificate for this seed: one cycle and
        # four singleton protections. Learn portable versions of those
        # protections for all blocked cycles, without fixing any seed colors.
        relevant = np.unique(C[blocked])
        for e in relevant:
            indices = np.flatnonzero(sole == e)
            rng.shuffle(indices)
            for k in indices[:16]:
                red_edges = tuple(sorted(int(v) for v in rows[k] if v != e))
                clause = (*red_edges,offset+int(e))
                if clause not in seen_clauses:
                    seen_clauses.add(clause)
                    solver.add_clause(list(clause))
        if len(stats) >= 500:
            status = "500 distinct seeds"
            break

print("termination:",status,"seeds:",len(stats),"learned protection clauses:",len(seen_clauses))
print("componentwise minima/maxima:",np.min(stats,axis=0).tolist(),np.max(stats,axis=0).tolist())
print("seeds with every active edge protected:",sum(r[2]==r[3] for r in stats))
print("fewest fully protected cycles, seed:",best)
```
