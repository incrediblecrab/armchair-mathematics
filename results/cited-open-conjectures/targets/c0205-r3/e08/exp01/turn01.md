```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

I = tuple(range(7))
V = tuple(range(14))
ALL = (1 << 14) - 1
deletions = [sum(1 << v for v in s) for d in range(3) for s in combinations(V, d)]
assert len(deletions) == 106

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def flood(rows, live, root):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        fresh = rows[b.bit_length()-1] & live & ~seen
        todo |= fresh
        seen |= fresh
    return seen

def parent_code(rows, live, root):
    # Nibble v is the parent of v; 15 means root or deleted.
    parent = [15] * 14
    seen = 1 << root
    queue = [root]
    for v in queue:
        fresh = rows[v] & live & ~seen
        for w in bits(fresh):
            parent[w] = v
            queue.append(w)
        seen |= fresh
    assert seen == live
    return format(sum(p << (4*v) for v,p in enumerate(parent)), "014x")

def audit(M, E, Q, pi):
    rows = list(M) + [sum(1 << (7+i) for i in I if M[i] >> j & 1) for j in I]
    for i,j in E:
        rows[7+i] |= 1 << j
        rows[7+j] |= 1 << i
    for i in Q:
        rows[i] |= 1 << (7+pi[i])
    rev = [sum(1 << u for u in V if rows[u] >> v & 1) for v in V]
    deg = [(rev[v].bit_count(), rows[v].bit_count()) for v in V]
    assert deg == [(4,3)]*7 + [(3,4)]*7
    for s in deletions:
        live = ALL ^ s
        root = next(bits(live))
        assert flood(rows, live, root) == flood(rev, live, root) == live
    cuts = {}
    for u in V:
        for v in bits(rows[u]):
            rows[u] ^= 1 << v
            for s in deletions:
                if s & ((1 << u) | (1 << v)):
                    continue
                U = flood(rows, ALL ^ s, u)
                if not (U >> v & 1):
                    cuts[u,v] = (s,U)
                    break
            rows[u] ^= 1 << v
            if (u,v) in cuts:
                s,U = cuts[u,v]
                W = ALL ^ (U|s)
                assert [(a,b) for a in bits(U) for b in bits(rows[a]&W)] == [(u,v)]
            elif u < 7 or v >= 7:
                raise AssertionError(("removable light arc",u,v))
    assert all(((7+i,j) in cuts) == ((7+j,i) in cuts) for i,j in E)
    crit = tuple(t for t,(i,j) in enumerate(E) if (7+i,j) in cuts)
    if len(crit) == 5:
        print("HIT: A_i=i, B_i=7+i; adjacency rows =", rows)
        print("degree pairs (in,out) =", deg)
        print("trees: (deleted mask, forward parent code, reverse parent code); "
              "low nibble = parent of vertex 0; f = deleted or least surviving root")
        print([(s, parent_code(rows, ALL^s, next(bits(ALL^s))),
                   parent_code(rev, ALL^s, next(bits(ALL^s)))) for s in deletions])
        print("sole-crossing cuts (tail,head,S mask,U mask); W=complement(S union U)")
        print([(u,v,s,U) for (u,v),(s,U) in sorted(cuts.items())], flush=True)
    return crit

def x(i,j):
    assert i != j
    return 1 + 7*i + j

def q(i):
    return 50+i

def exact(cnf, lits, d):
    if not 0 <= d <= len(lits):
        cnf.append([])
        return
    cnf.extend([*c] for c in combinations(lits, len(lits)-d+1))
    cnf.extend([-a for a in c] for c in combinations(lits, d+1))

def at_least_groups(cnf, groups, k):
    # At least k distinct external neighbors, each represented by its incoming literals.
    if k <= 0:
        return
    if len(groups) < k:
        cnf.append([])
        return
    for omit in combinations(range(len(groups)), k-1):
        cnf.append([a for j,g in enumerate(groups) if j not in omit for a in g])

def search(E):
    N = [{j for a,j in E if a == i} | {a for a,j in E if j == i} for i in I]
    cols = [4-len(n) for n in N]
    cnf = []
    for i in I:
        exact(cnf, [x(i,j) for j in I if j != i] + [q(i)], 3)
        exact(cnf, [x(j,i) for j in I if j != i], cols[i])
    exact(cnf, [q(i) for i in I], 3)
    domains = [set() for _ in E]

    for mask in range(1,128):
        T = set(bits(mask))
        O = sorted(set(I)-T)
        H = set().union(*(N[i] for i in T))
        # Necessary out-neighborhood bounds for A_T and B_T respectively.
        at_least_groups(cnf, [[q(i)] for i in sorted(T)] +
                        [[x(i,j) for i in sorted(T)] for j in O], 3)
        at_least_groups(cnf, [[x(j,i) for i in sorted(T)] for j in O], 3-len(H))

        # In a heavy-arc witness, U_A and W_B cannot both be nonempty:
        # their class bounds require >=3-|S_A| and >=3-|S_B| matching
        # contacts respectively. These contacts are disjoint, but total only 3.
        # Thus U is pure B, or reversal makes W a pure-B tail shore for the mate.
        budget = 3-len(H)
        if budget < 0:
            continue
        eligible = [t for t,(a,b) in enumerate(E)
                    if (a in T and N[b]&T == {a}) or (b in T and N[a]&T == {b})]
        if not eligible:
            continue
        for exc in combinations(O, min(budget,len(O))):
            allowed = T.union(exc)
            if any(cols[i] > len(allowed)-1 for i in T):
                continue
            zeros = frozenset(x(j,i) for j in O if j not in exc for i in T)
            for t in eligible:
                domains[t].add(zeros)

    nxt = 57
    selectors = {}
    goals = []
    for domain in domains:
        g = nxt
        nxt += 1
        goals.append(g)
        kept = []
        for z in sorted(domain, key=lambda a:(len(a),tuple(sorted(a)))):
            if any(y <= z for y in kept):
                continue
            kept.append(z)
            if z not in selectors:
                selectors[z] = nxt
                cnf.extend([[-nxt,-a] for a in sorted(z)])
                nxt += 1
        cnf.append([-g] + [selectors[z] for z in kept])

    feasible = [0]*6
    best = None
    with Solver(name="g4", bootstrap_with=cnf) as solver:
        for size in range(5,-1,-1):
            for target in combinations(range(5),size):
                if not solver.solve(assumptions=[goals[t] for t in target]):
                    continue
                feasible[size] += 1
                if best is None:
                    pos = set(a for a in solver.get_model() if a > 0)
                    Q = tuple(i for i in I if q(i) in pos)
                    M = tuple(sum(1 << j for j in I if j != i and x(i,j) in pos) for i in I)
                    best = (target,Q,M)
    print("F", E, "realizable target subsets by size 0..5", feasible, flush=True)
    if best is not None:
        target,Q,M = best
        for swap in [()] + list(combinations(Q,2)):
            pi = {i:i for i in Q}
            if swap:
                i,j = swap
                pi[i],pi[j] = j,i
            crit = audit(M,E,Q,pi)
            assert crit == target, (E,Q,M,pi,crit,target)
        print("  audited maximum: edge indices", target, "Q", Q, "M row masks", M,
              "(all four involutions)", flush=True)
    return feasible

forests = sorted(tuple(sorted(tuple(sorted(e)) for e in G.edges()))
                 for G in nx.graph_atlas_g()
                 if len(G) == 7 and G.number_of_edges() == 5 and nx.is_forest(G))
print("unlabeled five-edge forests:", len(forests), flush=True)
total = [0]*6
hist = Counter()
for E in forests:
    f = search(E)
    total = [a+b for a,b in zip(total,f)]
    hist[max((i for i,n in enumerate(f) if n), default=-1)] += 1
print("TOTAL realizable (forest, target subset) pairs by size:", total)
print("Forest histogram by maximum; -1 means no strongly 3-connected completion:", dict(sorted(hist.items())))
```
