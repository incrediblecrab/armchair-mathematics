```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import lcm
from shutil import which
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22
from scipy.optimize import linprog

print("Local generators:", {k: which(k) for k in ("plantri", "geng", "nauty-geng", "buckygen")}, flush=True)
start = monotonic()
p = F(3, 8)

# For K selected ports, 2*1[K>=2] >= K - 1 + 1[K=0].
# Thus every feasible LP has objective >= (9/8 - 1 + 3/8)/2 = 1/4.
# An optimal eight-row primal can have two full, three singleton, three empty masks.
def eight(n, edges, P):
    fixed = (7, 11, 19)  # bits 0,1 common; one private bit per port
    var = lambda v, i: 8*v+i+1
    cnf = [[-var(u,i), -var(v,i)] for u,v in edges for i in range(8)]
    six = list(combinations(range(8), 6))
    for v in range(n):
        if v in P:
            m = fixed[P.index(v)]
            cnf.extend([[var(v,i) if m>>i&1 else -var(v,i)] for i in range(8)])
        else:
            cnf.extend([[var(v,i) for i in S] for S in six])
    with Minisat22(bootstrap_with=cnf) as s:
        s.conf_budget(1800)
        if s.solve_limited() is not True:
            return None
        pos = set(x for x in s.get_model() if x > 0)
    rows = [sum(1<<i for i in [i for i in range(8) if var(v,i) in pos][:3]) for v in range(n)]
    assert all(m.bit_count() == 3 for m in rows)
    assert all(not (rows[u] & rows[v]) for u,v in edges)
    counts = Counter(sum((rows[v]>>i)&1 for v in P) for i in range(8))
    assert counts == {0:3, 1:3, 3:2}
    return rows

def integral(values):
    q = [F(float(x)).limit_denominator(10**7) for x in values]
    d = lcm(*(x.denominator for x in q))
    nums = [int(x*d) for x in q]
    dt = np.int64 if d + sum(map(abs,nums)) < 2**59 else object
    return d, np.array(nums, dtype=dt)

def unrestricted(g):
    n = len(g)
    assert nx.check_planarity(g)[0] and max(dict(g.degree()).values()) <= 3
    assert not any(nx.triangles(g).values()) and nx.number_of_selfloops(g) == 0
    S = list(nx.find_cliques(nx.complement(g)))
    B = np.zeros((n,len(S)), dtype=np.int8)
    for j,I in enumerate(S):
        B[I,j] = 1
    r = linprog(np.ones(len(S)), A_ub=-B, b_ub=-np.ones(n), method="highs-ds")
    assert r.success, r.message
    js = np.flatnonzero(r.x > 0)
    d,a = integral(r.x[js])
    assert min(a) >= 0 and min(B[:,js] @ a) >= d
    _,b = integral(-r.ineqlin.marginals)
    w = list(map(int,b))
    assert min(w) >= 0
    adj = [sum(1<<u for u in g[v]) for v in range(n)]
    @lru_cache(None)
    def mwis(t):
        if not t:
            return 0
        v = max((i for i in range(n) if t>>i&1), key=lambda i:(adj[i]&t).bit_count())
        rest = t ^ (1<<v)
        return max(mwis(rest), w[v]+mwis(rest & ~adj[v]))
    W,A = sum(w),mwis((1<<n)-1)
    assert F(W,A) == F(int(sum(a)),d)
    print("UNRESTRICTED", sorted(g.edges()), "weights",w,"W,A",W,A,
          "8A-3W",8*A-3*W,"chi_f",str(F(W,A)),flush=True)

def full_lp(n, edges, P):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(edges)
    cap = g.copy()
    cap.add_edges_from((n,v) for v in P)
    assert nx.check_planarity(cap)[0] and not any(nx.triangles(cap).values())
    adj = [sum(1<<u for u in g[v]) for v in range(n)]
    S = [0]
    for v in range(n):
        S += [s | (1<<v) for s in S if not (s & adj[v])]
    pm = sum(1<<v for v in P)
    k = np.array([(s & pm).bit_count() for s in S])
    M = np.array([[1]*len(S)]+[[(s>>v)&1 for s in S] for v in range(n)]+[k == 0], dtype=np.int8)
    c = (k >= 2).astype(np.int64)
    r = linprog(c,A_eq=M[:-1],b_eq=[1]+[3/8]*n,A_ub=-M[-1:],b_ub=[-3/8],method="highs-ds")
    if r.status == 2:
        print("Empty-bound failure:",n,edges,P,flush=True)
        unrestricted(cap)
        raise SystemExit
    assert r.success, r.message
    js = np.flatnonzero(r.x > 0)
    d,a = integral(r.x[js])
    mass = M[:,js] @ a
    assert min(a) >= 0 and mass[0] == d and all(8*int(x)==3*d for x in mass[1:-1])
    assert 8*int(mass[-1]) >= 3*d
    h,b = integral([*r.eqlin.marginals, -r.ineqlin.marginals[0]])
    assert b[-1] >= 0 and np.all(M.T @ b <= h*c)
    opt = F(int(c[js] @ a),d)
    assert opt == (F(int(b[0]))+p*sum(map(int,b[1:])))/h
    cert = (d,[(S[j],int(t)) for j,t in zip(js,a)],h,list(map(int,b)))
    if opt > F(1,2):
        print("Two-port-count failure:",n,edges,P,str(opt),cert,flush=True)
        j = nx.disjoint_union(g,g)
        j.add_edges_from((v,n+v) for v in P)
        unrestricted(j)
        raise SystemExit
    return opt,cert

# The Hamilton cycle separates the sphere into two disks. Put the cap center
# outside. Outside chords cannot span a port, and chords on either page cannot
# cross. Two stacks therefore enumerate all planar capped presentations.
def cases(n):
    sym = [tuple((a+j*i)%n for i in range(n)) for a in range(n) for j in (1,-1)]
    for P in combinations(range(n),3):
        if any((u-v)%n in (1,n-1) for u,v in combinations(P,2)):
            continue
        images = [tuple(sorted(t[v] for v in P)) for t in sym]
        if P != min(images):
            continue
        assert P[0] == 0
        stab = [t for t,q in zip(sym,images) if q == P]
        free = [i for i in range(n) if i not in P]
        gapend = {i:next((v for v in P if v>i),n) for i in free}
        seen, chords, stacks = set(), [], [[],[]]
        def dfs(j):
            rem = len(free)-j
            pending = len(stacks[0])+len(stacks[1])
            if rem < pending:
                return
            if rem == 0:
                key = min(tuple(sorted(tuple(sorted((t[u],t[v]))) for u,v in chords)) for t in stab)
                if key not in seen:
                    seen.add(key)
                    yield P,key
                return
            v = free[j]
            if stacks[1] and gapend[stacks[1][-1]] != gapend[v]:
                return
            for side,stack in enumerate(stacks):
                if stack and 3 <= v-stack[-1] <= n-3:
                    u = stack.pop()
                    chords.append((u,v))
                    yield from dfs(j+1)
                    chords.pop()
                    stack.append(u)
                if rem >= pending+2 and (not side or v+3 < gapend[v]):
                    stack.append(v)
                    yield from dfs(j+1)
                    stack.pop()
        yield from dfs(0)

worst = F(-1)
for n in (9,11,13,15,17,19,21,23):
    hist,methods = Counter(),Counter()
    complete = True
    cycle = [(i,(i+1)%n) for i in range(n)]
    for P,chords in cases(n):
        if monotonic()-start > 255:
            complete = False
            break
        edges = cycle+list(chords)
        rows = eight(n,edges,P)
        if rows is not None:
            opt,cert,method = F(1,4),rows,"eight-row primal + universal dual"
        else:
            opt,cert = full_lp(n,edges,P)
            method = "general rational primal/dual"
        hist[opt] += 1
        methods[method] += 1
        if opt > worst:
            worst = opt
            print("RECORD",n,"cycle plus chords",chords,"ports",P,"opt",str(opt),
                  "method",method,"certificate",cert,flush=True)
    print("ORDER",n,"complete",complete,"count",sum(hist.values()),
          "exact LP optima",{str(q):v for q,v in sorted(hist.items())},
          "methods",dict(methods),"seconds",round(monotonic()-start,1),flush=True)
    if n in (9,11,13):
        assert sum(hist.values()) == {9:1,11:2,13:12}[n]
    if not complete:
        break
```
