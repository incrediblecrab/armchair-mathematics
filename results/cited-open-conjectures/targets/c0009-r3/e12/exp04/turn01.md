```python
from itertools import combinations, product
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Glucose4

D = {0, 4, 5, 9, 10, 14, 15, 18}
site = [s for s in range(19) for _ in range(1 + (s in D))]
n = len(site)
V = range(n)
copies = [[v for v in V if site[v] == s] for s in range(19)]
def red(i, j):
    return min((site[i]-site[j]) % 19, (site[j]-site[i]) % 19) <= 3

assert n == 27
print("blue edges", sum(not red(i,j) for i,j in combinations(V,2)), flush=True)
solver = Glucose4()
p = [[0]*n for _ in V]
nv = 0
for i,j in combinations(V,2):
    nv += 1
    p[i][j], p[j][i] = nv, -nv
for i,j,k in combinations(V,3):
    solver.add_clause([-p[i][j], -p[j][k], p[i][k]])
    solver.add_clause([p[i][j], p[j][k], -p[i][k]])
for group in copies:
    if len(group) == 2:
        solver.add_clause([p[group[0]][group[1]]])

# In a six-clique Q, if x precedes Q and is red to its last
# vertex, x followed by an alternating traversal of Q is a red P7.
# Use the reflected implication as well.
cliques = set()
for s in range(19):
    block = [v for v in V if (site[v]-s) % 19 < 4]
    cliques.update(combinations(block,6))
for Q in sorted(cliques):
    for y in Q:
        for sign in (1,-1):
            nv += 1
            solver.add_clause([nv] + [-sign*p[z][y] for z in Q if z != y])
            for x in V:
                if x not in Q and red(x,y):
                    solver.add_clause([-nv] + [-sign*p[x][z] for z in Q])
print("six-cliques", len(cliques), flush=True)

# Cut inside anchor c. Sites c-3,...,c can have copies on both
# sides of the cut. Lift their early and late copies 19 units apart.
# Every remaining interval of allowable anchors meets [c,c+19].
# An order of these intervals is feasible iff it respects all
# strict disjoint-interval precedences: greedy earliest anchors suffice.
def branches():
    for c in range(19):
        split_sites = [(c+i) % 19 for i in (-3,-2,-1,0)]
        for split in product(*(range(1+len(copies[s])) for s in split_sites)):
            x = [c+(s-c) % 19 for s in site]
            for d,(s,k) in enumerate(zip(split_sites,split)):
                for h,v in enumerate(copies[s]):
                    x[v] = c-3+d + 19*(h >= k)
            fixed = tuple(p[i][j] for i in V for j in V if x[i]+3 < x[j])
            yield c,split,fixed

def model_order():
    m = {x for x in solver.get_model() if x > 0}
    def truth(lit):
        return (abs(lit) in m) == (lit > 0)
    return sorted(V, key=lambda j: sum(truth(p[i][j]) for i in V if i != j))

def violations(w):
    # Grow a traversal inward; only the endpoint opposite the
    # most recently used endpoint can be replaced at each step.
    adj = [sum(1 << j for j in V if i != j and red(w[i],w[j])) for i in V]
    out = set()
    def grow(l,r,at_right,mask,depth):
        if depth == 7:
            if mask not in out:
                out.add(mask)
            return
        cand = adj[r if at_right else l] & ((1 << r)-(1 << (l+1)))
        while cand:
            b = cand & -cand
            cand -= b
            k = b.bit_length()-1
            if at_right:
                grow(k,r,False,mask|b,depth+1)
            else:
                grow(l,k,True,mask|b,depth+1)
    for i,j in combinations(V,2):
        if adj[i] >> j & 1:
            m = (1 << i) | (1 << j)
            grow(i,j,True,m,2)
            grow(i,j,False,m,2)
    return [tuple(w[i] for i in V if m >> i & 1) for m in sorted(out)]

def audit(w):
    t = (0,6,1,5,2,4,3)
    arcs = lambda a: list(zip(a,a[1:]))
    f = arcs(t)
    g = arcs(tuple(6-i for i in t))
    A = [[red(x,y) for y in w] for x in w]
    hits = [0,0]
    for q in combinations(V,7):
        for k,edges in enumerate((f,g)):
            hits[k] += all(A[q[i]][q[j]] for i,j in edges)
    blue = sum(all(not A[q[i]][q[(i+1)%5]] for i in range(5))
               for q in combinations(V,5))
    return hits,blue

start = monotonic()
pending = []
stats = Counter()
for c,split,fixed in branches():
    stats["branches"] += 1
    if solver.solve(assumptions=fixed):
        pending.append((c,split,fixed))
    else:
        stats["clique_rejections"] += 1
print("after clique constraints", dict(stats), "pending",len(pending), flush=True)

seen = set()
for c,split,fixed in pending:
    if monotonic()-start > 235:
        break
    fixed_ids = {abs(x) for x in fixed}
    while solver.solve(assumptions=fixed):
        w = model_order()
        bad = violations(w)
        stats["DP_orders"] += 1
        if not bad:
            print("CANDIDATE", c,split,[site[i] for i in w],
                  "direct audit",audit(w),"denominators",comb(n,7),comb(n,5),
                  flush=True)
            raise SystemExit
        clauses = [tuple(-p[a][b] for a,b in zip(q,q[1:])) for q in bad]
        clauses.sort(key=lambda t: (sum(abs(v) not in fixed_ids for v in t),t))
        for clause in clauses[:100]:
            assert clause not in seen
            seen.add(clause)
            solver.add_clause(clause)
        if monotonic()-start > 235:
            break
    else:
        stats["additional_rejections"] += 1
        continue
    break
print("final", dict(stats), "red order clauses",len(seen),
      "unresolved",len(pending)-stats["additional_rejections"],
      "seconds",round(monotonic()-start,2), flush=True)
```
