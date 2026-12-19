```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def subsets(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

def experiment(k, w):
    start = monotonic()
    V, F = range(8), 255
    W = [sum(w[i] for i in bits(m)) for m in range(256)]
    clauses, top = [], 0
    def var():
        nonlocal top
        top += 1
        return top

    E = {(i,j): var() for i in V for j in V if i != j}
    O, I = [var() for i in V], [var() for i in V]
    for i in V:
        clauses.append([O[i], I[i]])  # no (k,k) class
        support = F ^ (1 << i)
        for high, adj in ((O[i], {j:E[i,j] for j in bits(support)}),
                          (I[i], {j:E[j,i] for j in bits(support)})):
            for m in subsets(support):
                rest = support ^ m
                for threshold, guard in ((k, []), (k+1, [-high])):
                    if W[m] < threshold and all(W[m]+w[j] >= threshold for j in bits(rest)):
                        clauses.append(guard + [adj[j] for j in bits(rest)])
                if W[m] > k and all(W[m]-w[j] <= k for j in bits(m)):
                    clauses.append([high] + [-adj[j] for j in bits(m)])

    # Lex leaders for permutations exchanging two equal-weight classes.
    for a,b in combinations(V, 2):
        if w[a] != w[b]:
            continue
        p = list(V)
        p[a], p[b] = b,a
        pairs = [(h[i], h[p[i]]) for i in V for h in (O,I)]
        pairs += [(v, E[p[i],p[j]]) for (i,j),v in E.items()]
        seen, pref = set(), None
        for x,y in pairs:
            key = tuple(sorted((x,y)))
            if x == y or key in seen:
                continue
            seen.add(key)
            guard = [-pref] if pref is not None else []
            clauses.append(guard + [x,-y])
            z = var()
            clauses.extend([guard + [x,y,z], guard + [-x,-y,z],
                            [-z,x,-y], [-z,-x,y]])
            if pref is not None:
                clauses.append([-z,pref])
            pref = z

    witness = {e:[] for e in E}
    cutmasks = []
    strong_clauses = 0
    for t in range(256):
        if W[t] >= k:
            continue
        live = F ^ t
        for x in subsets(live):
            y = live ^ x
            if not x or not y:
                continue
            cross = [(i,j) for i in bits(x) for j in bits(y)]
            # Smaller crossing rectangles imply larger ones.
            if not any(W[t]+w[i] < k and side != 1 << i
                       for side in (x,y) for i in bits(side)):
                clauses.append([E[e] for e in cross])
                strong_clauses += 1
            if W[t] != k-1:
                continue
            # For a heavy singleton-to-singleton crossing, deleting its head
            # separates the two sides if |T|<k-1. Thus |T|=k-1 is necessary.
            if (any(W[x]+W[t]-w[i] < k for i in bits(x)) or
                any(W[y]+W[t]-w[j] < k for j in bits(y))):
                continue
            cm = sum(1 << (8*i+j) for i,j in cross)
            cutmasks.append(cm)
            for e in cross:
                i,j = e
                if w[i] == w[j] == 1:
                    z = var()
                    witness[e].append(z)
                    for f in cross:
                        if f != e:
                            clauses.append([-z,-E[f]])

    bad = []
    for (i,j),v in E.items():
        nonheavy = [-v,-O[i],-I[j]]
        if w[i] > 1 and w[j] > 1:
            clauses.append(nonheavy)  # prescribed forest filter
            continue
        b = var()
        bad.append(b)
        clauses.extend([[-b,v],[-b,O[i]],[-b,I[j]]])
        # The independent-twin obstruction makes a heavy arc with a
        # nonsingleton endpoint removable. Only singleton pairs have witnesses.
        clauses.append(nonheavy + [b] + witness[i,j])
    with ITotalizer(lits=bad, ubound=len(bad), top_id=top) as tot:
        clauses.extend(tot.cnf.clauses)
        rhs = list(tot.rhs)

    def decode(model):
        pos = set(v for v in model if v > 0)
        arcs = {(i,j) for (i,j),v in E.items() if v in pos}
        rows = [sum(1 << j for a,j in arcs if a == i) for i in V]
        cols = [sum(1 << i for i,b in arcs if b == j) for j in V]
        heavy = {(i,j) for i,j in arcs if W[rows[i]] > k and W[cols[j]] > k}
        assert all(min(W[rows[i]],W[cols[i]]) >= k and
                   max(W[rows[i]],W[cols[i]]) > k for i in V)
        packed = sum(1 << (8*i+j) for i,j in arcs)
        critical = set()
        for cm in cutmasks:
            hit = cm & packed
            if hit and not hit & (hit-1):
                e = divmod(hit.bit_length()-1, 8)
                if w[e[0]] == w[e[1]] == 1:
                    critical.add(e)
        return len(heavy-critical), rows, sorted(heavy-critical), sorted(heavy & critical)

    def check_expanded(record):
        score, rows, predicted, _ = record
        cls = [i for i in V for _ in range(w[i])]
        n = len(cls)
        full = (1 << n)-1
        adj = [sum(1 << v for v in range(n) if rows[i] >> cls[v] & 1) for i in cls]
        rev = [sum(1 << u for u in range(n) if adj[u] >> v & 1) for v in range(n)]
        def reach(arr, root, live, tail=-1, headbit=0):
            seen = front = 1 << root
            while front:
                nxt = 0
                for u in bits(front):
                    nxt |= arr[u] & (~headbit if u == tail else -1)
                front = nxt & live & ~seen
                seen |= front
            return seen
        survivors = [full ^ sum(1 << a for a in s)
                     for d in range(k) for s in combinations(range(n),d)]
        for live in survivors:
            root = (live & -live).bit_length()-1
            assert reach(adj, root, live) == reach(rev, root, live) == live
        missing, critical_count, removable_count = set(), 0, 0
        for u in range(n):
            for v in bits(adj[u]):
                both = (1 << u) | (1 << v)
                critical = any(not (reach(adj,u,live,u,1 << v) >> v & 1)
                               for live in survivors if live & both == both)
                if critical:
                    critical_count += 1
                else:
                    removable_count += 1
                    missing.add((cls[u],cls[v]))
                    assert adj[u].bit_count() > k and rev[v].bit_count() > k
        assert missing == set(predicted) and len(missing) == score
        print("expanded", k, "deletions", len(survivors), "critical/removable arcs",
              (critical_count,removable_count), "degree pairs (out,in)",
              [(adj[cls.index(i)].bit_count(),rev[cls.index(i)].bit_count()) for i in V],
              flush=True)

    print("instance", k, "strong clauses", strong_clauses, "witness selectors",
          sum(map(len,witness.values())), "CNF clauses", len(clauses), flush=True)
    with Solver(name='cadical195', bootstrap_with=clauses) as sat:
        assert sat.solve()
        best = decode(sat.get_model())
        lo = 0
        print("initial",k,best,flush=True)
        for budget in (3000, 20000, 100000, 300000):
            tried = set()
            while lo < best[0] and monotonic()-start < 118:
                available = [b for b in range(lo,best[0]) if b not in tried]
                if not available:
                    break
                bound = min(available, key=lambda b: abs(2*b-(lo+best[0]-1)))
                tried.add(bound)
                sat.conf_budget(budget)
                ans = sat.solve_limited(assumptions=[-rhs[bound]])
                if ans is False:
                    lo = bound+1
                elif ans is True:
                    best = decode(sat.get_model())
                    assert best[0] <= bound
                print("bound",k,bound,ans,"interval",(lo,best[0]),
                      "seconds",round(monotonic()-start,1),flush=True)
        print("RESULT",k,"interval",(lo,best[0]),
              "rows, unwitnessed, witnessed heavy",best[1:],flush=True)
        check_expanded(best)

for k,w in [(4,(1,1,1,1,1,2,2,3)),(5,(1,1,1,1,1,2,3,4))]:
    experiment(k,w)
```
