```python
from itertools import combinations, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
import numpy as np
import networkx as nx
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
I = range(7)
V = (1 << 14) - 1
def mask(xs):
    return sum(1 << x for x in xs)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

seps = [mask(s) for k in range(3) for s in combinations(range(14), k)]
assert len(seps) == 106
# All ordered two-separator cuts, without assuming either side is reachable.
a = np.arange(V + 1, dtype=np.int32)
parts = [(a[(a & s == 0) & (a != 0) & (a != V ^ s)], V ^ s)
         for s in seps if s.bit_count() == 2]
L = np.concatenate([l for l, live in parts])
R = np.concatenate([live ^ l for l, live in parts])
assert len(L) == 91 * 4094
lx, ly, rx, ry = L & 127, L >> 7, R & 127, R >> 7

# Bit 7*i+j denotes P[i,j]. A cut forbids P on two rectangles,
# because the same variable also supplies the reversed Y arc.
outer = np.array([[sum((v & ~(1 << i)) << (7*i) for i in bits(u))
                   for v in range(128)] for u in range(128)], dtype=np.uint64)
F = outer[lx, rx] | outer[ry, ly]
Ft = outer[rx, lx] | outer[ly, ry]
pop = np.array([m.bit_count() for m in range(128)], dtype=np.int8)
def room(M, i):
    return 6 - pop[(M >> (7*i)) & 127]
rowok = np.ones(len(L), dtype=bool)
tight = np.zeros(len(L), dtype=np.int32)
for i in I:
    n = room(F, i)
    rowok &= n >= 2
    tight |= (n == 2).astype(np.int32) << i

Ts = set()
for tri in combinations(I, 3):
    Ts.add(tuple((i, i) for i in tri))
    for i in tri:
        j, k = (z for z in tri if z != i)
        Ts.add(tuple(sorted(((i, i), (j, k), (k, j)))))
assert len(Ts) == 140

def orbits(Q):
    edges = set(Q)
    autos = [p for p in permutations(I)
             if all(tuple(sorted((p[i], p[j]))) in edges for i, j in Q)]
    def image(p, t):
        return tuple(sorted((p[i], p[j]) for i, j in t))
    left = Ts.copy()
    reps = []
    while left:
        t = min(left)
        orb = {image(p, t) for p in autos}
        assert orb <= left
        reps.append((t, len(orb)))
        left -= orb
    fixed = sum(image(p, t) == t for p in autos for t in Ts)
    assert fixed == len(autos) * len(reps) and sum(w for _, w in reps) == 140
    return reps

def exactly(vs, k):
    return (list(map(list, combinations(vs, len(vs)-k+1))) +
            [[-v for v in c] for c in combinations(vs, k+1)])

def reach(rows, root, live):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def rup(cnf, proof):
    # Check additions by unit propagation in a different engine. Keeping
    # deleted derived clauses is sound because each was already verified.
    with Minisat22() as ck:
        for c in cnf:
            if not ck.add_clause(c, no_return=False):
                return 0
        n = 0
        for line in list(proof) + ["0"]:
            if line.startswith("d"):
                continue
            ls = list(map(int, line.split()))
            assert ls[-1] == 0
            c = ls[:-1]
            ok, _ = ck.propagate(assumptions=[-v for v in c])
            assert not ok, ("non-RUP addition", line)
            n += 1
            if not c or not ck.add_clause(c, no_return=False):
                return n
    raise AssertionError("no contradiction")

def adjacency(Q, T, P):
    d = [0]*14
    for i, j in Q:
        d[7+i] |= 1 << j
        d[7+j] |= 1 << i
    for i, j in T:
        d[i] |= 1 << (7+j)
    for i, j in P:
        d[i] |= 1 << j
        d[7+j] |= 1 << (7+i)
    return d

def check_model(Q, T, P):
    d = adjacency(Q, T, P)
    rev = [mask(i for i in range(14) if d[i] >> j & 1) for j in range(14)]
    assert [(d[i].bit_count(), rev[i].bit_count()) for i in range(14)] == \
           [(3,4)]*7 + [(4,3)]*7
    bad = set()
    for s in seps:
        live = V ^ s
        root = next(bits(live))
        l = reach(d, root, live)
        if l == live:
            r = reach(rev, root, live)
            if r == live:
                continue
            l = live ^ r
        r = live ^ l
        assert all(not (d[i] & r) for i in bits(l))
        f = int(outer[l&127, r&127] | outer[r>>7, l>>7])
        bad.add(tuple(1+b for b in bits(f)))
    if bad:
        return sorted(bad)
    # Independent positive certificate: direct reachability after deleting
    # each individual arc, using only separators that avoid its endpoints.
    cert = {}
    for u in range(14):
        for v in bits(d[u]):
            h = d.copy()
            h[u] ^= 1 << v
            for s in seps:
                if s.bit_count() != 2 or s & ((1<<u) | (1<<v)):
                    continue
                l = reach(h, u, V ^ s)
                if not (l >> v & 1):
                    r = V ^ (s | l)
                    assert [(a,b) for a in bits(l) for b in bits(d[a]&r)] == [(u,v)]
                    cert[u,v] = (l,s,r)
                    break
            assert (u,v) in cert
    print("HIT: zero-based x_i=i, y_i=7+i; Q,T,P =", Q,T,P,
          "adjacency row masks =", d, "deletions passed =", len(seps),
          "critical arcs =", len(cert),
          "five (arc: (L,S,R) masks) =", {(7+i,j):cert[7+i,j] for i,j in Q},
          flush=True)
    return None

def run(name, Q, expected=None):
    Q = tuple(sorted(tuple(sorted(e)) for e in Q))
    deg = [sum(i in e for e in Q) for i in I]
    reps = orbits(Q)
    if expected is not None:
        assert len(reps) == expected
    ok = rowok.copy()
    for i in I:
        ok &= room(Ft, i) >= 4-deg[i]
    crossed = np.zeros(len(L), dtype=np.int32)
    for b,(i,j) in enumerate(Q + tuple((j,i) for i,j in Q)):
        crossed |= (((ly >> i) & (rx >> j) & 1) << b)
    pools = []
    for b in range(5):
        h = ok & (crossed == 1 << b)
        pools.append((lx[h], ry[h], tight[h], F[h]))
    stats = Counter()
    usable = Counter()
    digest = sha256()
    for T, weight in reps:
        U = mask(i for i,j in T)
        cnf = []
        for i in I:
            cnf += exactly([1+7*i+j for j in I if i != j], 3-(U>>i & 1))
            cnf += exactly([1+7*j+i for j in I if i != j], 4-deg[i])
        last = 49
        counts = []
        for x,y,t,f in pools:
            h = (t & ~U) == 0
            for i,j in T:
                h &= (((x >> i) & (y >> j) & 1) == 0)
            fs = np.unique(f[h])
            counts.append(len(fs))
            choices = []
            for z in fs:
                last += 1
                choices.append(last)
                cnf.extend([[-last, -1-b] for b in bits(int(z))])
            cnf.append(choices)
        usable[sum(n > 0 for n in counts)] += 1
        needed = False
        while True:
            with Glucose4(bootstrap_with=cnf, with_proof=True) as sat:
                if not sat.solve():
                    steps = rup(cnf, sat.get_proof())
                    stats["checked_UNSAT"] += 1
                    stats["labelled_T"] += weight
                    stats["RUP_additions_used"] += steps
                    stats["orbits_needing_connectivity"] += int(needed)
                    digest.update(repr((Q,T,cnf)).encode() + b"\n")
                    break
                m = set(sat.get_model())
            P = [(i,j) for i in I for j in I if i != j and 1+7*i+j in m]
            extra = check_model(Q, T, P)
            if extra is None:
                return True
            needed = True
            cnf.extend(map(list,extra))
            stats["connectivity_clauses_added"] += len(extra)
    print(name, "Q", Q, "orbits", len(reps), dict(stats),
          "locally_supported_edge_count:orbits", sorted(usable.items()),
          "final_CNF_manifest_SHA256", digest.hexdigest(),
          "elapsed_s", round(monotonic()-start,1), flush=True)
    return False

jobs = [
    ("P4+P3", [(0,1),(1,2),(2,3),(4,5),(5,6)], 53),
    ("K1,3+P3", [(0,1),(0,2),(0,3),(4,5),(5,6)], 36),
]
# A seven-index five-edge forest has exactly two components. After the
# requested starters, finish the other shapes of the same hypothesis.
for size in (5,6):
    for j,g in enumerate(nx.nonisomorphic_trees(size)):
        p = {v:i for i,v in enumerate(sorted(g))}
        e = [(p[u],p[v]) for u,v in g.edges()]
        if size == 5:
            e.append((5,6))
        jobs.append((f"tree{size}.{j}+tree{7-size}",e,None))
assert len(jobs) == 11
for name,Q,expected in jobs:
    if monotonic()-start > 235:
        print("time guard before", name, flush=True)
        break
    if run(name,Q,expected):
        break
```
