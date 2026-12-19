```python
from itertools import combinations
from collections import Counter
from pysat.card import ITotalizer
from pysat.solvers import Minisat22

seed = [262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129]
V = range(14)
B = [1 << i for i in V]
F = (1 << 14) - 1

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(H):
    return [sum(B[i] for i in V if H[i] & B[j]) for j in V]

C0 = transpose(seed)
heavy = [(i,j) for i in V for j in bits(seed[i])
         if seed[i].bit_count() > 3 and C0[j].bit_count() > 3]

def witness_domains(H):
    N = [0] * (F+1)
    tight = []
    for x in range(1,F+1):
        b = x & -x
        N[x] = N[x ^ b] | H[b.bit_length()-1]
        if x.bit_count() <= 11:
            slack = N[x].bit_count() - x.bit_count() - 3
            if slack < 0:
                return None
            if slack == 0:
                tight.append(x)
    w = {(i,j): [] for i in V for j in bits(H[i])}
    for x in tight:
        for i in bits(x):
            for j in bits(H[i] & ~N[x ^ B[i]]):
                w[i,j].append((x,(F ^ N[x]) | B[j]))
    return w

def pv(i,j):
    return 1 + 14*i + j

def optimize(H,w):
    C = transpose(H)
    low = [i for i in V if H[i].bit_count() == 4]
    lowcols = {j for j in V if C[j].bit_count() == 4}
    clauses = []
    for g in ([[pv(i,j) for j in V] for i in V] +
              [[pv(i,j) for i in V] for j in V]):
        clauses.append(g)
        clauses.extend([-a,-b] for a,b in combinations(g,2))
    top = 14**2
    selectors = {}
    for (i,j),opts in w.items():
        disj = [pv(i,j)]
        for x,z in opts:
            if (x,z) not in selectors:
                top += 1
                selectors[x,z] = top
                clauses.extend([-top,-pv(u,v)] for u in bits(x) for v in bits(z))
            disj.append(selectors[x,z])
        clauses.append(disj)

    # A size-d thinning leaves 7+d degree-four rows and 7+d degree-four
    # columns. Every bijection pairs at least 2d of these rows to these
    # columns. Such a pair avoids (3,3) precisely when it is a nonentry.
    objectives = []
    for cost in (lambda i,j: j in lowcols and bool(H[i] & B[j]),
                 lambda i,j: not (j in lowcols and not (H[i] & B[j]))):
        flags = []
        for i in low:
            top += 1
            flags.append(top)
            for j in V:
                clauses.append([-pv(i,j), top if cost(i,j) else -top])
        with ITotalizer(lits=flags, ubound=len(flags)-1, top_id=top) as t:
            clauses.extend(t.cnf.clauses)
            objectives.append((len(flags),list(t.rhs)))
            top = t.top_id

    with Minisat22(bootstrap_with=clauses) as sat:
        def optimum(obj):
            size,rhs = obj
            def feasible(k):
                return sat.solve(assumptions=[] if k == size else [-rhs[k]])
            lo,hi = 0,size
            while lo < hi:
                mid = (lo+hi)//2
                if feasible(mid):
                    hi = mid
                else:
                    lo = mid+1
            assert feasible(lo)
            model = set(sat.get_model())
            return lo,tuple(next(j for j in V if pv(i,j) in model) for i in V)
        minimum,p = optimum(objectives[0])
        nonrepair,q = optimum(objectives[1])
        maximum = len(low) - nonrepair
        assert minimum == sum(p[i] in lowcols and bool(H[i] & B[p[i]]) for i in low)
        assert maximum == sum(q[i] in lowcols and not (H[i] & B[q[i]]) for i in low)
        return minimum,p,maximum,q

deletions = [sum(B[i] for i in t) for s in range(3) for t in combinations(V,s)]
def reach(D,i,live):
    seen = front = B[i]
    while front:
        adj = 0
        for u in bits(front):
            adj |= D[u]
        front = adj & live & ~seen
        seen |= front
    return seen

def replay(H,p):
    D = [sum(B[v] for v in V if i != v and H[i] & B[p[v]]) for i in V]
    R = transpose(D)
    good = tuple(i for i in V if D[i].bit_count() == R[i].bit_count() == 3)
    for s in deletions:
        live = F ^ s
        start = next(bits(live))
        assert reach(D,start,live) == reach(R,start,live) == live
    cuts = {}
    for i in V:
        for j in bits(D[i]):
            reduced = D.copy()
            reduced[i] ^= B[j]
            for s in deletions:
                if s & (B[i] | B[j]):
                    continue
                x = reach(reduced,i,F ^ s)
                if x & B[j]:
                    continue
                y = F ^ (x | s)
                assert [(u,v) for u in bits(x) for v in bits(D[u] & y)] == [(i,j)]
                cuts[i,j] = (x,s)
                break
            else:
                raise AssertionError(("removable",i,j))
    return D,good,cuts

profile = Counter()
best = None
repair_bound_excludes = 0
replays = 0
for d in range(1,8):
    for m in combinations(heavy,d):
        if len({i for i,j in m}) != d or len({j for i,j in m}) != d:
            continue
        H = [seed[i] | B[i] for i in V]
        for i,j in m:
            H[i] ^= B[j]
        w = witness_domains(H)
        if w is None:
            continue
        forced = [e for e,opts in w.items() if not opts]
        if len({i for i,j in forced}) != len(forced) or len({j for i,j in forced}) != len(forced):
            continue
        minimum,p,maximum,q = optimize(H,w)
        D,good,cuts = replay(H,p)
        replays += 1
        assert len(good) == minimum and minimum >= 2*d-maximum
        if p != q:
            replay(H,q)
            replays += 1
        if minimum == 0:
            print("COUNTEREXAMPLE",m,p,D,cuts,flush=True)
        repair_bound_excludes += maximum < 2*d
        profile[d,minimum,maximum] += 1
        key = (minimum,d,m)
        if best is None or key < best[0]:
            best = (key,p,D,good,len(cuts))
assert sum(profile.values()) == 18
print("(thinning size, minimum (3,3) count, maximum degree-four/degree-four nonedge pairs): matrices")
for k,v in sorted(profile.items()):
    print(k,v)
print("excluded by maximum repairs < 2d:",repair_bound_excludes,"of 18")
print("nearest miss ((minimum,d,thinning), p, outgoing masks, (3,3) vertices, critical arcs):",best)
print("optimal representatives replayed:",replays,"with",len(deletions),"vertex-deletion checks each")
```
