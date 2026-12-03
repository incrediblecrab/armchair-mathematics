```python
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

art = Path(mkdtemp(prefix="balanced553-", dir="."))
pool, base = IDPool(), CNF()
V = range(25)
part = lambda v: v // 5
edges = {(u, v): pool.id() for u, v in combinations(V, 2) if part(u) != part(v)}
assert len(edges) == 250

def arc(u, v):
    assert part(u) != part(v)
    return edges[u, v] if u < v else -edges[v, u]

def cyclic_pairs(c):
    return zip(c, c[1:] + c[:1])

for u in V:
    lits = [arc(u, v) for v in V if part(v) != part(u)]
    base.extend(CardEnc.equals(lits=lits, bound=10, vpool=pool,
                               encoding=EncType.seqcounter).clauses)

fixed = tuple(5*i for i in range(5))
for u, v in cyclic_pairs(fixed):
    base.append([arc(u, v)])
orders = {}
for t in (1, 2):
    orders[t] = []
    for p in permutations(range(1, 5)):
        c = tuple(5*i+t for i in (0,) + p)
        f = pool.id()
        orders[t].append((f, c))
        for u, v in cyclic_pairs(c):
            base.append([-f, arc(u, v)])
    fs = [f for f, _ in orders[t]]
    assert len(fs) == 24
    base.append(fs)
    for a, b in combinations(fs, 2):
        base.append([-a, -b])

def mergers(out, seeds):
    paths = [[c[i:] + c[:i] for i in range(5)] for c in seeds]
    for a, b, c in product(*paths):
        for x, y in ((b, c), (c, b)):
            if (out[a[-1]] >> x[0] & 1 and out[x[-1]] >> y[0] & 1
                    and out[y[-1]] >> a[0] & 1):
                yield a + x + y

parts = [31 << (5*i) for i in range(5)]

def unrestricted(out):
    # The smallest selected vertex of class 0 is necessarily 0, 1, or 2.
    for start in range(3):
        allowed = ((1 << 25) - 1) ^ ((1 << start) - 1)
        @lru_cache(None)
        def dfs(v, used):
            if used.bit_count() == 15:
                return () if out[v] >> start & 1 else None
            nxt = out[v] & allowed & ~used
            for m in parts:
                if (m & used).bit_count() == 3:
                    nxt &= ~m
            while nxt:
                b = nxt & -nxt
                nxt ^= b
                w = b.bit_length() - 1
                tail = dfs(w, used | b)
                if tail is not None:
                    return (w,) + tail
            return None
        tail = dfs(start, 1 << start)
        dfs.cache_clear()
        if tail is not None:
            return (start,) + tail
    return None

# First model only: the layer tournament is cyclic, with layers 0,1,2
# inducing a transitive triple. This exercises the unrestricted fallback.
control = []
for (u, v), e in edges.items():
    i, s = divmod(u, 5)
    j, t = divmod(v, 5)
    forward = (t-s) % 5 in (1, 2) if s != t else (j-i) % 5 in (1, 2)
    control.append(e if forward else -e)

blocks, stats = [], Counter()
stop = "256-model budget"
begin = monotonic()
with Solver(name="g4", bootstrap_with=base.clauses) as solver:
    for it in range(256):
        if monotonic() - begin > 65:
            stop = "time budget"
            break
        solver.conf_budget(20000)
        sat = solver.solve_limited(assumptions=control if it == 0 else [])
        if sat is not True:
            stop = "raw UNSAT" if sat is False else "conflict budget"
            break
        model = set(solver.get_model())
        out = [0]*25
        for (u, v), e in edges.items():
            a, b = (u, v) if e in model else (v, u)
            out[a] |= 1 << b
        assert all(m.bit_count() == 10 for m in out)
        assert all(sum(m >> v & 1 for m in out) == 10 for v in V)
        seeds = [fixed] + [next(c for f, c in orders[t] if f in model) for t in (1, 2)]
        cycles = list(mergers(out, seeds))
        if cycles:
            stats["models_with_seed_merger"] += 1
        else:
            stats["models_needing_unrestricted_search"] += 1
            witness = unrestricted(out)
            if witness is None:
                print("SURVIVOR; edge bits in lexicographic cross-class pair order:",
                      "".join(str(int(e in model)) for e in edges.values()))
                print("outdegrees:", [m.bit_count() for m in out], "seeds:", seeds)
                raise SystemExit("Requires independent all-selections counting before acceptance.")
            cycles = [witness]
        for c in cycles:
            assert len(c) == len(set(c)) == 15
            assert [sum(part(v) == i for v in c) for i in range(5)] == [3]*5
            assert all(out[u] >> v & 1 for u, v in cyclic_pairs(c))
            clause = [-arc(u, v) for u, v in cyclic_pairs(c)]
            solver.add_clause(clause)
            blocks.append(clause)
        if it == 0:
            assert stats["models_needing_unrestricted_search"] == 1
            print("Transitive-layer control: no seed merger; unrestricted cycle:", cycles[0])

raw = CNF(from_clauses=base.clauses)
raw.extend(blocks)
raw.to_file(str(art / "cycle-refinements.cnf"))
print("Cycle refinement:", dict(stats), "witness clauses:", len(blocks), "stop:", stop, flush=True)
if stop == "raw UNSAT":
    with Solver(name="g4", bootstrap_with=raw.clauses, with_proof=True) as s:
        assert not s.solve()
        (art / "cycle-refinements.drat").write_text("\n".join(s.get_proof()) + "\n")

# Independent universal exclusion for the SAME parameter. In a 3-per-class
# selection, degrees sum to 12 at each vertex. If every outdegree is 4..8,
# Proposition 2.5 applies: Delta^0-delta^0 <= 4 = (15-3-2*3+2)/2.
def bad_selections(d):
    coeff = [1]
    for n in d:
        local = [comb(n, h)*comb(5-n, 3-h) for h in range(4)]
        new = [0]*(len(coeff)+3)
        for i, a in enumerate(coeff):
            for h, b in enumerate(local):
                new[i+h] += a*b
        coeff = new
    assert sum(coeff) == 10**4
    return sum(a for h, a in enumerate(coeff) if min(h, 12-h) < 4)

profiles = {d: bad_selections(d) for d in product(range(6), repeat=4) if sum(d) == 10}
N, own = comb(5, 3)**5, comb(4, 2)
B = max(profiles.values())
print("Sorted degree profile -> bad choices among the 10^4 other-class selections:")
print({d: b for d, b in profiles.items() if tuple(sorted(d)) == d})
print("Maximum:", B, "bad incidences per vertex <=", own*B,
      "selections satisfying Proposition 2.5 >=", N-25*own*B, "of", N)
assert 25*own*B < N

# A counterexample must cover all N selections by bad selected vertices.
# Some vertex w must then cover at least ceil(N/25). Encode this necessary
# condition, independently of the sampled cycle clauses, and retain an LRAT
# refutation. Profile selectors are linked to the actual orientation bits.
cert = CNF(from_clauses=base.clauses)
heavy = [pool.id() for _ in V]
cert.append(heavy)
heavy_disjunction = len(cert.clauses)
unit_hints = []
for v in V:
    counts = []
    for j in range(5):
        if j == part(v):
            continue
        group = [arc(v, 5*j+i) for i in range(5)]
        flags = [pool.id() for _ in range(6)]
        counts.append(flags)
        for mask in range(32):
            cert.append([(-a if mask >> i & 1 else a) for i, a in enumerate(group)]
                        + [flags[mask.bit_count()]])
        for a, b in combinations(flags, 2):
            cert.append([-a, -b])
    ps = {d: pool.id() for d in profiles}
    cert.append(list(ps.values()))
    domain = len(cert.clauses)
    hints = []
    for d, p in ps.items():
        for j in range(4):
            cert.append([-p, counts[j][d[j]]])
        if 25*own*profiles[d] < N:
            cert.append([-heavy[v], -p])
            hints.append(len(cert.clauses))
    unit_hints.append(hints + [domain])

cnfpath, proofpath = art / "cover-exclusion.cnf", art / "cover-exclusion.lrat"
cert.to_file(str(cnfpath))
first = len(cert.clauses) + 1
with proofpath.open("w") as f:
    for v in V:
        print(first+v, -heavy[v], 0, *unit_hints[v], 0, file=f)
    print(first+25, 0, *range(first, first+25), heavy_disjunction, 0, file=f)

# Replay every LRAT hint against the saved DIMACS, not the generating objects.
db = [None] + CNF(from_file=str(cnfpath)).clauses
for line in proofpath.read_text().splitlines():
    nums = list(map(int, line.split()))
    z = nums.index(0)
    cid, clause, hints = nums[0], nums[1:z], nums[z+1:-1]
    assert cid == len(db) and nums[-1] == 0 and hints
    assigned = {-a for a in clause}
    for k, h in enumerate(hints):
        assert 0 < h < cid and not any(a in assigned for a in db[h])
        free = [a for a in db[h] if -a not in assigned]
        if k == len(hints)-1:
            assert not free
        else:
            assert len(free) == 1
            assigned.add(free[0])
    db.append(clause)
assert db[-1] == []
print("Cover CNF: variables", cert.nv, "clauses", len(cert.clauses),
      "; 26 LRAT additions verified, ending in the empty clause.")
for p in sorted(art.iterdir()):
    print(p, p.stat().st_size, "bytes; SHA256", sha256(p.read_bytes()).hexdigest())
```
