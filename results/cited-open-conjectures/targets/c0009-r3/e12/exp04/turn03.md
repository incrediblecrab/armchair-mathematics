```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

S, N = 19, 27
D = {0, 4, 5, 9, 10, 14, 15, 18}
site = [s for s in range(S) for _ in range(1 + (s in D))]
V = range(N)
pairs = list(combinations(V, 2))

def dist(s, t, m):
    return min((s-t) % m, (t-s) % m)

# Check whether the radius-two variant really needs a separate search.
gaps = [2,1,1]*4 + [2,1]
emb = [sum(gaps[:i]) for i in range(14)]
assert sum(gaps) == S
assert all((dist(i,j,14) <= 2) == (dist(emb[i],emb[j],S) <= 3)
           for i,j in combinations(range(14),2))
assert all((emb[(i+k)%14]-emb[i]) % S <= 3 for i in range(14) for k in range(3))
print("14-site embedding preserving colors, anchors and cuts:", emb, flush=True)

R = [[dist(s,t,S) <= 3 for t in site] for s in site]
p = [[0]*N for _ in V]
base, gates, options = [], [], []
nv = 0
for i,j in pairs:
    nv += 1
    p[i][j],p[j][i] = nv,-nv
    if site[i] == site[j]:
        base.append([nv])
for i,j,k in combinations(V,3):
    base.extend(([-p[i][j],-p[j][k],p[i][k]],
                 [p[i][j],p[j][k],-p[i][k]]))
for cut in range(S):
    nv += 1
    g = nv
    gates.append(g)
    opt = []
    for s in site:
        t = (s-cut+3)%S-3
        if t <= 0:
            nv += 1
            opt.append(((-nv,t),(nv,t+S)))
        else:
            opt.append(((0,t),))
    options.append(opt)
    for i,j in pairs:
        for h,a in opt[i]:
            for k,b in opt[j]:
                if abs(a-b) > 3:
                    base.append([-g] + ([-h] if h else []) + ([-k] if k else [])
                                + [p[i][j] if a<b else p[j][i]])

def zig(t):
    return tuple(i//2 if i%2 == 0 else t-1-i//2 for i in range(t))

def dp(w, t):
    left = [(i,) for i in V]
    right = left.copy()
    bad = set()
    for gap in range(1,N):
        for i in range(N-gap):
            j = i+gap
            if not R[w[i]][w[j]]:
                continue
            f, g = (i,)+right[j], (j,)+left[i]
            for a in (f,g):
                for h in range(len(a)-t+1):
                    bad.add(tuple(w[k] for k in sorted(a[h:h+t])))
            if len(f) > len(left[i]):
                left[i] = f
            if len(g) > len(right[j]):
                right[j] = g
    return (max(map(len,left)), max(map(len,right))), bad

def direct(w):
    A = [[R[i][j] for j in w] for i in w]
    hits = [0,0]
    for a,b,c,d,e,f,g in combinations(V,7):
        hits[0] += A[a][g] and A[g][b] and A[b][f] and A[f][c] and A[c][e] and A[e][d]
        hits[1] += A[g][a] and A[a][f] and A[f][b] and A[b][e] and A[e][c] and A[c][d]
    blue = sum(not(A[a][b] or A[b][c] or A[c][d] or A[d][e] or A[e][a])
               for a,b,c,d,e in combinations(V,5))
    return hits,blue

# Rerun a single disjunction of all rejected cuts. No clique lemmas,
# no previously learned SAT clauses, and no assumptions in this proof.
def prove(cuts, bans):
    cnf = base + bans + [[gates[c] for c in cuts]]
    with Glucose4(bootstrap_with=cnf, with_proof=True) as proofsolver:
        assert not proofsolver.solve()
        proof = proofsolver.get_proof()
    added = 0
    with Minisat22(bootstrap_with=cnf) as checker:
        for line in proof:
            if line.startswith("d"):
                continue
            tokens = list(map(int,line.split()))
            assert tokens[-1] == 0
            clause = tokens[:-1]
            assert not checker.propagate(assumptions=[-x for x in clause])[0]
            checker.add_clause(clause)
            added += 1
        assert not checker.propagate()[0]
    return added

start = monotonic()
open_cuts = list(range(S))
optimum = {}
best = None
for t in range(7,N+1):
    if not open_cuts or monotonic()-start > 225:
        break
    z = zig(t)
    traversals = (z, tuple(t-1-i for i in z))
    unsat, bans = [], []
    orders = 0
    with Glucose4(bootstrap_with=base) as sat:
        for c in open_cuts:
            while monotonic()-start < 225:
                sat.conf_budget(3000)
                status = sat.solve_limited(assumptions=[gates[c]])
                if status is None:
                    continue
                if not status:
                    unsat.append(c)
                    break
                pos = set(v for v in sat.get_model() if v>0)
                def true(h):
                    return (abs(h) in pos) == (h>0)
                w = sorted(V,key=lambda j:sum(true(p[i][j]) for i in V if i!=j))
                heights, bad = dp(w,t)
                orders += 1
                if not bad:
                    anchors = []
                    for v in w:
                        lo, = [a for h,a in options[c][v] if not h or true(h)]
                        a = max(lo,anchors[-1] if anchors else 0)
                        assert a <= min(S,lo+3)
                        assert (c+a-site[v]) % S <= 3
                        anchors.append(a)
                    assert max(heights) == t-1
                    optimum[c] = t-1
                    record = (max(heights),c,heights,w,anchors)
                    if best is None or record[:2] < best[:2]:
                        best = record
                    break
                for q in sorted(bad):
                    # Only add a blocker after directly establishing that
                    # the indicated rank order contains an actual red path.
                    assert len(set(q)) == t
                    assert any(all(R[q[a]][q[b]] for a,b in zip(u,u[1:]))
                               for u in traversals)
                    clause = [-p[a][b] for a,b in zip(q,q[1:])]
                    sat.add_clause(clause)
                    bans.append(clause)
            else:
                break
    rup = prove(unsat,bans) if unsat else 0
    print("forbidden length",t,"rejected cuts",unsat,"RUP additions checked",rup,
          "DP orders",orders,"directly checked order blockers",len(bans),
          "assigned optima",dict(sorted(optimum.items())),
          "seconds",round(monotonic()-start,2),flush=True)
    open_cuts = unsat

if best is not None:
    h,c,heights,w,anchors = best
    print("best cut",c,"word",[site[i] for i in w],"relative anchors",anchors,
          "orientation maxima",heights,"direct red P7 counts and blue C5 count",
          direct(w),"subset denominators",comb(N,7),comb(N,5),flush=True)
print("certified per-cut minimax histogram",dict(Counter(optimum.values())),
      "unassigned",S-len(optimum),flush=True)
```
