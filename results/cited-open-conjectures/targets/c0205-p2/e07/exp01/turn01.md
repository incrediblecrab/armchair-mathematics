```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Enumerate unordered triples of trees, preserving the row/column colors.
def colored_trees():
    types = {s: [] for s in range(1, 13)}
    for s in types:
        trees = [nx.empty_graph(1)] if s == 1 else nx.nonisomorphic_trees(s)
        for g in trees:
            color = nx.bipartite.color(g)
            centers = nx.center(g)
            seen = set()
            for flip in (0, 1):
                def code(v, parent):
                    return (color[v] ^ flip, tuple(sorted(
                        code(w, v) for w in g[v] if w != parent)))
                key = min(code(v, None) for v in centers)
                if key in seen:
                    continue
                seen.add(key)
                rows = sorted(v for v in g if color[v] == flip)
                cols = sorted(set(g) - set(rows))
                if max(len(rows), len(cols)) <= 7:
                    masks = tuple(sum(1 << j for j, c in enumerate(cols)
                                      if c in g[r]) for r in rows)
                    types[s].append((masks, len(cols)))
    return types

def forests():
    types = colored_trees()
    for a in range(1, 5):
        for b in range(a, (14-a)//2 + 1):
            c = 14-a-b
            for i, t in enumerate(types[a]):
                for j, u in enumerate(types[b]):
                    if a == b and j < i:
                        continue
                    for k, v in enumerate(types[c]):
                        if b == c and k < j:
                            continue
                        parts = (t, u, v)
                        if sum(len(r) for r, _ in parts) != 7:
                            continue
                        masks, comps = [], []
                        off = 0
                        for rs, nc in parts:
                            comp = list(range(len(masks), len(masks)+len(rs)))
                            comp += list(range(7+off, 7+off+nc))
                            comps.append(tuple(comp))
                            masks.extend(z << off for z in rs)
                            off += nc
                        assert off == 7
                        yield tuple(masks), comps

def transpose(rs):
    return tuple(sum(1 << i for i, z in enumerate(rs) if z >> j & 1)
                 for j in range(7))

# Each high vertex has exactly 5 entries and 9 nonneighbors. A tree of
# order t has 10-t unused nonneighbors, by witness disjointness.
# A leaf with small side q wastes q-2. At q<=3 there are four low
# neighbors outside the opposite side and at most one further column.
# No low filler fits (it needs >=2 high neighbors). At q=3 two high
# fillers must both equal the entire five-column complement. If it
# contains a high neighbor, their identical supports preclude criticality
# there by expansion; otherwise they are two isolates. Two isolates
# would leave a tree of order 12, already over capacity.
def initial():
    counts = Counter()
    viable = []
    for rs, comps in forests():
        counts["all"] += 1
        deg = [z.bit_count() for z in rs + transpose(rs)]
        if max(deg) > 4:
            counts["no mixed matching at high vertex"] += 1
        elif any(len(c) > 10 for c in comps):
            counts["component capacity"] += 1
        elif any(2*sum(deg[v] == 1 for v in c) > 10-len(c) for c in comps):
            counts["leaf lower bound q>=4"] += 1
        else:
            viable.append((rs, comps, deg))
    assert counts["all"] == 1981, counts
    print("Initial screen:", dict(counts), "survived:", len(viable), flush=True)
    return viable

layouts = {
    "path+edge": (3, 1, 4, 0, 0, 0, 0),
    "opposite stars": (3, 4, 4, 0, 0, 0, 0),
    "row star+two edges": (3, 4, 8, 0, 0, 0, 0),
}

class Formula:
    def __init__(self):
        self.pool = IDPool(start_from=2)
        self.cs = [[1]]  # +/-1 represent constants
    def var(self):
        return self.pool.id()
    def add(self, *xs):
        s = set(xs)
        if 1 not in s and not any(-x in s for x in s):
            self.cs.append(list(s - {-1}))
    def eq(self, xs, n):
        n -= xs.count(1)
        xs = [x for x in xs if abs(x) != 1]
        if n < 0 or n > len(xs):
            self.cs.append([])
        elif n == 0 or n == len(xs):
            for x in xs:
                self.add(x if n else -x)
        else:
            self.cs.extend(CardEnc.equals(xs, n, vpool=self.pool,
                                          encoding=EncType.seqcounter).clauses)
    def some(self, xs):
        a = self.var()
        self.add(-a, *xs)
        for x in xs:
            self.add(-x, a)
        return a

def base(rs, ll):
    f = Formula()
    A = [[(1 if (rs[i] >> j) & 1 else -1) if i < 7 and j < 7 else
          (1 if (ll[i-7] >> (j-7)) & 1 else -1) if i >= 7 and j >= 7 else
          f.var() for j in range(14)] for i in range(14)]
    M = [[f.var() if (i < 7) != (j < 7) else -1
          for j in range(14)] for i in range(14)]
    for i in range(14):
        for j in range(14):
            f.add(-M[i][j], A[i][j])
    for T, P in ((A, M), (list(zip(*A)), list(zip(*M)))):
        for i in range(14):
            f.eq(list(T[i]), 5 if i < 7 else 4)
            f.eq(list(P[i]), 1)
        # If N(b) is contained in N(i) and b has a high neighbor y,
        # the heavy edge iy cannot have a witness. Adding b to its U
        # keeps N(U) unchanged and violates expansion; |U|+1 <= 11.
        for i in range(7):
            for b in range(14):
                if b == i or (b < 7 and 1 not in T[b][:7]):
                    continue
                if any(p == 1 and q == -1 for p, q in zip(T[b], T[i])):
                    continue
                ds = []
                for p, q in zip(T[b], T[i]):
                    if p == -1 or q == 1 or p == q:
                        continue
                    if p == 1:
                        ds.append(-q)
                    elif q == -1:
                        ds.append(p)
                    else:
                        z = f.var()
                        f.add(-z, p)
                        f.add(-z, -q)
                        ds.append(z)
                f.add(*ds)
    return f, A, M

def rectangle(f, A, ll, x, y, leaf=None):
    U = [f.var() for _ in range(14)]
    W = [f.var() for _ in range(14)]
    f.add(U[x])
    f.add(W[y])
    if leaf is None:
        f.eq(U+W, 12)
    else:
        f.eq(U, 4 if leaf < 7 else 8)
        f.eq(W, 8 if leaf < 7 else 4)
    for i in range(14):
        for j in range(14):
            if (i, j) != (x, y):
                f.add(-U[i], -W[j], -A[i][j])
    a, b = f.some(U[7:]), f.some(W[7:])
    for pat, selected, other, haslow in (
            (ll, U, W, a), (transpose(ll), W, U, b)):
        d = [z.bit_count() for z in transpose(pat)]
        if sum(v > 0 for v in d) == 3:
            # Tightness of all seven low rows: if U meets them, at
            # most two high rows are outside U. Transpose for W.
            for tri in combinations(selected[:7], 3):
                f.add(-haslow, *tri)
            for j in range(7):
                if d[j] < 2:
                    f.add(-haslow, -other[7+j])
    for i, mask in enumerate(ll):
        for j in range(7):
            if mask >> j & 1:
                f.add(-a, -b, U[7+i], W[7+j])
    mix = f.var()
    f.add(-mix, a)
    f.add(-mix, b)
    f.add(-a, -b, mix)
    return U, W, mix

def check_leaf(rs, ll, leaf):
    cs = transpose(rs)
    x, y = ((leaf, rs[leaf].bit_length()-1) if leaf < 7 else
            (cs[leaf-7].bit_length()-1, leaf-7))
    f, A, _ = base(rs, ll)
    rectangle(f, A, ll, x, y, leaf)
    with Solver(name="m22", bootstrap_with=f.cs) as s:
        return s.solve()

def deletion_failure(out, deletions):
    for S in deletions:
        active = 16383 ^ S
        for start in range(14):
            if not (active >> start & 1):
                continue
            reached = todo = 1 << start
            while todo:
                bit = todo & -todo
                todo ^= bit
                more = out[bit.bit_length()-1] & active & ~reached
                reached |= more
                todo |= more
            if reached != active:
                return S, reached
    return None

def joint(rs, comps, lower, ll):
    f, A, M = base(rs, ll)
    R = {}
    mixtures = []
    for x, mask in enumerate(rs):
        for y in range(7):
            if mask >> y & 1:
                u, w, m = rectangle(f, A, ll, x, y)
                R[x, y] = (u, w)
                mixtures.append(m)
    if ll == layouts["opposite stars"]:
        for i, j in combinations(mixtures, 2):
            f.add(-i, -j)
    for (x, y), (i, j) in combinations(R, 2):
        if x == i or y == j:
            side = int(x == i)
            for a, b in zip(R[x, y][side], R[i, j][side]):
                f.add(-a, -b)
    for c in comps:
        leaves = [v for v in c if v in lower]
        spare = 10-len(c)-sum(lower[v]-2 for v in leaves)
        for v in leaves:
            if v < 7:
                z = R[v, rs[v].bit_length()-1][0]
            else:
                z = R[transpose(rs)[v-7].bit_length()-1, v-7][1]
            for fn, n in ((CardEnc.atleast, lower[v]),
                          (CardEnc.atmost, lower[v]+spare)):
                f.cs.extend(fn(z, n, vpool=f.pool,
                               encoding=EncType.seqcounter).clauses)
    dels = [sum(1 << v for v in t) for k in range(3)
            for t in combinations(range(14), k)]
    assert len(dels) == 106
    refined = 0
    with Solver(name="m22", bootstrap_with=f.cs) as s:
        while s.solve():
            true = set(s.get_model())
            match = [next(j for j in range(14) if M[i][j] in true)
                     for i in range(14)]
            out = [sum(1 << t for t in range(14)
                       if t != i and A[i][match[t]] in true) for i in range(14)]
            fail = deletion_failure(out, dels)
            if fail is None:
                indeg = [sum(z >> j & 1 for z in out) for j in range(14)]
                assert all((z.bit_count(), indeg[i]) != (3, 3)
                           for i, z in enumerate(out))
                cert = {}
                for i, z in enumerate(out):
                    for j in range(14):
                        if z >> j & 1:
                            sub = out.copy()
                            sub[i] ^= 1 << j
                            cut = deletion_failure(sub, dels)
                            assert cut is not None
                            cert[i, j] = cut
                print("COUNTEREXAMPLE outmasks:", out, "matching:", match,
                      "arc: (deleted mask, reachable mask):", cert, flush=True)
                return True, refined
            S, L = fail
            # This zero rectangle has size sum >=12, impossible for
            # any valid contraction, not just the current matching.
            block = {A[i][match[t]] for i in range(14) if L >> i & 1
                     for t in range(14) if not ((S | L) >> t & 1)}
            assert 1 not in block
            s.add_clause(list(block - {-1}))
            refined += 1
    return False, refined

viable = initial()
for label, ll in layouts.items():
    counts = Counter()
    for rs, comps, deg in viable:
        lower = {v: (4 if check_leaf(rs, ll, v) else 5)
                 for v in range(14) if deg[v] == 1}
        if any(sum(lower[v]-2 for v in c if v in lower) > 10-len(c)
               for c in comps):
            counts["q=4 leaf/margin exclusion"] += 1
            continue
        print("Joint instance:", label, rs, lower, flush=True)
        found, refinements = joint(rs, comps, lower, ll)
        counts["joint SAT" if found else "joint UNSAT"] += 1
        counts["disconnected contractions rejected"] += refinements
        if found:
            break
    print(label, dict(counts), flush=True)
```
