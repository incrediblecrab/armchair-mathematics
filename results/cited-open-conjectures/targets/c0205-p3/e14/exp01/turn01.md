```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from operator import or_

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def shapes():
    lengths = range(1, 13)
    for t in combinations_with_replacement(lengths, 3):
        if sum(t) == 12:
            yield "PPP", tuple((i,) for i in t)
    for arms in combinations_with_replacement(lengths, 3):
        for p in lengths:
            q = 12 - sum(arms) - p
            if q >= p:
                yield "CPP", (arms, (p,), (q,))

def forests():
    seen = set()
    for kind, trees in shapes():
        flips = [(0,) if len(t) == 1 and t[0] % 2 else (0, 1) for t in trees]
        for colors in product(*flips):
            key = tuple(sorted(zip(trees, colors)))
            if key in seen:
                continue
            seen.add(key)
            adj, color = [], []
            for arms, c in key:
                root = len(adj)
                adj.append([])
                color.append(c)
                for length in arms:
                    v = root
                    for _ in range(length):
                        w = len(adj)
                        adj.append([v])
                        adj[v].append(w)
                        color.append(1 - color[v])
                        v = w
            assert len(adj) == 15 and sum(map(len, adj)) == 24
            if color.count(0) != 8:
                continue
            X, Y = ([v for v in range(15) if color[v] == c] for c in (0, 1))
            H = ([mask(Y.index(w) for w in adj[v]) for v in X],
                 [mask(X.index(w) for w in adj[v]) for v in Y])
            def rooted(v, parent):
                return tuple(sorted(rooted(w, v) for w in adj[v] if w != parent))
            # Rooting at the exceptional Y vertex fixes its bipartition.
            marks = {}
            for j, v in enumerate(Y):
                marks.setdefault(rooted(v, -1), j)
            yield kind, H, tuple(marks.values())

def options(H, E, side, z):
    # Work in D on X and in the reverse digraph on Y. In either orientation
    # every shore vertex has outdegree four, including its possible gate.
    h, other = H[side], H[1-side]
    m = len(h)
    full = (1 << m) - 1
    demand = [5 + int(side == 1 and i == z) - a.bit_count()
              for i, a in enumerate(h)]
    hood = [0] * (1 << m)
    for U in range(1, 1 << m):
        b = U & -U
        hood[U] = hood[U ^ b] | h[b.bit_length()-1]
    result = []
    for U in range(1, 1 << m):
        u, r = U.bit_count(), hood[U].bit_count()
        t = 4 - r                        # number of same-shore external predecessors
        o = m - u - t
        if t < 0 or o < 0:
            continue
        members = tuple(bits(U))
        if any(demand[j] > u - 1 + t for j in members):
            continue
        # At least four arcs leave U in an intact graph. At most t external
        # shore rows, of outdegree four each, can contribute to its demand.
        if sum(demand[j] for j in members) > min(u*(u-1), 4*u-4) + t*min(4, u):
            continue
        # O cannot send into U. Its external out-neighbors must be among
        # the t allowed rows and the distinct gate heads of rows in O.
        if o and (o < r or m-u-1 < 3 or (m-u-1 == 3 and o > 4)):
            continue
        W = U
        while W and hood[W].bit_count() + u - W.bit_count() + t >= 4:
            W = (W - 1) & U
        if W:
            continue
        covered = 0
        for e, (y, x) in enumerate(E):
            j, a = (x, y-8) if side == 0 else (y-8, x)
            if U & (1 << j) and other[a] & U == 1 << j:
                covered |= 1 << e
        if covered:
            for O in combinations(bits(full ^ U), o):
                result.append((side, U, mask(O), r, covered))
    return result

def reach(seed, allowed, adj):
    found = front = seed
    while front:
        front = reduce(or_, (adj[v] for v in bits(front)), 0) & allowed & ~found
        found |= front
    return found

ALL = (1 << 15) - 1
deletions = [mask(s) for i in range(4) for s in combinations(range(15), i)]
assert len(deletions) == 576

def solve(H, E, z, opts):
    from pysat.solvers import Glucose3
    with Glucose3() as sat:
        nv = 0
        def var():
            nonlocal nv
            nv += 1
            return nv
        def atmost(xs, n):
            for a in combinations(xs, n+1):
                sat.add_clause([-v for v in a])
        def exact(xs, n):
            assert 0 <= n <= len(xs)
            atmost(xs, n)
            atmost([-v for v in xs], len(xs)-n)

        A = {}
        flags = []
        matrices = []
        for s, m in enumerate((8, 7)):
            f = [var() for _ in range(m)]
            flags.append(f)
            exact(f, 4)
            M = {}
            matrices.append(M)
            for i in range(m):
                for j in range(m):
                    if i != j:
                        arc = (i, j) if s == 0 else (8+j, 8+i)
                        M[i, j] = A[arc] = var()
            for i in range(m):
                exact([f[i]] + [M[i,j] for j in range(m) if i != j], 4)
                exact([M[j,i] for j in range(m) if i != j],
                      5 + int(s == 1 and i == z) - H[s][i].bit_count())

        for x in range(8):
            for y in range(7):
                A[x, 8+y] = var()
        for s, m in enumerate((8, 7)):
            for i in range(m):
                gs = ([A[i,8+y] for y in range(7)] if s == 0 else
                      [A[x,8+i] for x in range(8)])
                atmost(gs, 1)
                f = flags[s][i]
                sat.add_clause([-f] + gs)
                for g in gs:
                    sat.add_clause([-g, f])

        witnesses = [[] for _ in E]
        for s, U, O, r, covered in opts:
            w = var()
            for e in bits(covered):
                witnesses[e].append(w)
            for i in bits(O):
                for j in bits(U):
                    sat.add_clause([-w, -matrices[s][i,j]])
            if O and r:
                for a in combinations([flags[s][i] for i in bits(O)], O.bit_count()-r+1):
                    sat.add_clause([-w, *a])
        for ws in witnesses:
            sat.add_clause(ws)

        rejected = 0
        while sat.solve():
            pos = {v for v in sat.get_model() if v > 0}
            arcs = sorted([*E, *(e for e, v in A.items() if v in pos)])
            out = [mask(j for i,j in arcs if i == v) for v in range(15)]
            inc = [mask(i for i,j in arcs if j == v) for v in range(15)]
            assert len(arcs) == len(set(arcs)) == 68 and all(i != j for i,j in arcs)
            assert all((inc[v].bit_count(), out[v].bit_count()) ==
                       ((5,4) if v < 8 else (4,5+int(v == 8+z))) for v in range(15))
            cuts = set()
            for S in deletions:
                live = ALL ^ S
                for direction, adj in enumerate((out, inc)):
                    P = reach(live & -live, live, adj)
                    if P != live:
                        L, R = (P, live^P) if direction == 0 else (live^P, P)
                        cuts.add((L,R))
            if cuts:
                rejected += 1
                for L, R in cuts:
                    assert not any(L >> i & R >> j & 1 for i,j in E)
                    sat.add_clause([v for (i,j),v in A.items() if L >> i & R >> j & 1])
                continue

            cert = []
            for i,j in arcs:
                adj = out.copy()
                adj[i] ^= 1 << j
                for S in deletions:
                    if S.bit_count() != 3 or S & ((1 << i) | (1 << j)):
                        continue
                    L = reach(1 << i, ALL ^ S, adj)
                    if not (L >> j & 1):
                        R = ALL ^ (L | S)
                        assert [(a,b) for a,b in arcs if L >> a & R >> b & 1] == [(i,j)]
                        cert.append(((i,j), tuple(bits(S)), tuple(bits(L))))
                        break
                else:
                    raise AssertionError(("missing blocker", i, j))
            print("COUNTEREXAMPLE; vertices 0..14; arcs:", arcs)
            print("Intact deletion checks: 576/576. Blockers (arc,S,L), R=complement:", cert)
            return True, rejected
        return False, rejected

counts, hist, survivors = Counter(), defaultdict(Counter), []
for kind, H, marks in forests():
    counts[kind, "colored forests"] += 1
    E = tuple((8+y, x) for x in range(8) for y in bits(H[0][x]))
    assert len(E) == 12
    xopts = options(H, E, 0, None)
    for z in marks:
        opts = xopts + options(H, E, 1, z)
        score = reduce(or_, (a[-1] for a in opts), 0).bit_count()
        hist[kind][score] += 1
        if score == 12:
            survivors.append((kind, H, E, z, opts))
print("Colored forest counts:", dict(counts))
print("Marked forest counts by number of pivots with local options:",
      {k: dict(sorted(v.items())) for k,v in hist.items()})
print("Marked forests requiring joint SAT:", len(survivors), flush=True)
joint_unsat = Counter()
rejected = 0
for kind, H, E, z, opts in survivors:
    found, n = solve(H, E, z, opts)
    rejected += n
    if found:
        break
    joint_unsat[kind] += 1
else:
    print("EXHAUSTED; joint UNSAT:", dict(joint_unsat),
          "; disconnected SAT models rejected:", rejected, "; counterexamples: 0")
```
