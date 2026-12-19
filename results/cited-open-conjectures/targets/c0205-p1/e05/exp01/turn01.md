```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
import networkx as nx

# A_i = i, B_i = 5+i. Forward arcs are A_i -> B_i for i < 4.
# Bit 5*i+j of H represents the heavy arc B_i -> A_j.
I = range(5)
pc = int.bit_count

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rectangle(rows, cols):
    return sum(cols << (5*i) for i in bits(rows))

def pack(rows):
    return sum(r << (5*i) for i, r in enumerate(rows))

def transpose(rows, n):
    return tuple(sum(1 << i for i in range(n) if rows[i] & (1 << j))
                 for j in range(n))

# Both the A internal matrix and the TRANSPOSED B internal matrix
# have row sums (2,2,2,2,3). Each has 11 ones. The five high degrees
# sum to 11+9=20 on either side, so every high degree is exactly four.
matrices = defaultdict(list)
choices = [[m for m in range(32) if not (m >> i & 1)
            and pc(m) == 2 + (i == 4)] for i in I]
for rows in product(*choices):
    sig = tuple(4 - pc(c) for c in transpose(rows, 5))
    matrices[sig].append(rows)
assert sum(map(len, matrices.values())) == 5184
full = {sig: (1 << len(ms)) - 1 for sig, ms in matrices.items()}

@cache
def row_allowed(sig, i, y):
    return sum(1 << t for t, m in enumerate(matrices[sig]) if not m[i] & y)

@cache
def allowed(sig, x, y):
    if not x or not y:
        return full[sig]
    b = x & -x
    return allowed(sig, x ^ b, y) & row_allowed(sig, b.bit_length()-1, y)

# Enumerate all separator placements once. For mixed cuts the two
# lower bounds exhaust all four forward arcs. Pure cuts must have
# both sides pure, by the five-vertex predecessor bound.
cuts = []
for s in range(1024):
    if pc(s) != 2:
        continue
    live = 1023 ^ s
    x = live
    while x:
        y = live ^ x
        xa, xb = x & 31, x >> 5
        ya, yb = y & 31, y >> 5
        if xb and ya and not (xa & yb & 15):
            pure = not xa and not yb
            mixed = (xa and yb
                     and pc(xa & 15) >= 3 - pc(s & 31)
                     and pc(yb & 15) >= 3 - pc(s >> 5))
            if (pure and pc(xb) >= 3 and pc(ya) >= 3) or mixed:
                assert pure or not (ya & xb & 15)
                cuts.append((rectangle(xb, ya), xa, ya, yb, xb, pure))
        x = (x - 1) & live

matchings = [sum(1 << (5*i+j) for i, j in zip(rs, cs))
             for rs in combinations(I, 3) for cs in permutations(I, 3)]
assert len(matchings) == 600
relabels = []
for p0 in permutations(range(4)):
    p = p0 + (4,)
    relabels.append((p, [sum(1 << p[j] for j in bits(m)) for m in range(32)]))

def tree_orbits():
    seen = set()
    for graph in nx.nonisomorphic_trees(10):
        left, right = nx.bipartite.sets(graph)
        if len(left) != 5:
            continue
        for tails, heads in [(left, right), (right, left)]:
            # S4 permits an arbitrary order of the four matched tails;
            # only the unmatched tail and the ordering of heads remain.
            for last in sorted(tails):
                rs = sorted(tails - {last}) + [last]
                for cs in permutations(sorted(heads)):
                    rows = tuple(sum(1 << j for j, v in enumerate(cs)
                                     if graph.has_edge(u, v)) for u in rs)
                    h = pack(rows)
                    if h in seen:
                        continue
                    orbit = {sum(t[r] << (5*p[i]) for i, r in enumerate(rows))
                             for p, t in relabels}
                    assert not (orbit & seen)
                    seen.update(orbit)
                    yield rows, h, len(orbit)
    assert len(seen) == 5**8

def reachable(rows, start, live):
    todo = found = 1 << start
    while todo:
        b = todo & -todo
        new = rows[b.bit_length()-1] & live & ~found
        todo = (todo ^ b) | new
        found |= new
    return found

deletions = [s for s in range(1024) if pc(s) <= 2]
assert len(deletions) == 56

def strong_checks(g):
    rev = transpose(g, 10)
    passed = 0
    for s in deletions:
        live = 1023 ^ s
        start = (live & -live).bit_length() - 1
        passed += (reachable(g, start, live) == live
                   and reachable(rev, start, live) == live)
    return passed

def certificate(g):
    out = []
    for u in range(10):
        for v in bits(g[u]):
            minus = list(g)
            minus[u] ^= 1 << v
            for s in deletions:
                if s & ((1 << u) | (1 << v)):
                    continue
                x = reachable(minus, u, 1023 ^ s)
                if not x & (1 << v):
                    out.append((u, v, tuple(bits(s)), tuple(bits(x))))
                    break
            else:
                raise AssertionError(("removable", u, v))
    return out

rep, labelled = Counter(), Counter()
individual_rep, individual_lab = Counter(), Counter()
check_hist = Counter()
first_hit = None

def tally(name, weight, n=1):
    rep[name] += n
    labelled[name] += n * weight

for hrows, h, weight in tree_orbits():
    tally("trees", weight)
    matching = next((m for m in matchings if h & m == m), 0)
    if not matching:
        continue
    tally("reverse matching", weight)
    sa = tuple(map(pc, transpose(hrows, 5)))
    sb = tuple(map(pc, hrows))
    if sa not in full or sb not in full:
        continue
    tally("both degree matrices feasible", weight)

    opts = {1 << e: set() for e in bits(h)}
    for cross, xa, ya, yb, xb, pure in cuts:
        e = h & cross
        if not e or e & (e-1):
            continue
        assert not pure or e & matching
        a = allowed(sa, xa, ya)
        if a:
            b = allowed(sb, yb, xb)
            if b:
                opts[e].add((a, b))
    num = sum(bool(o) for o in opts.values())
    individual_rep[num] += 1
    individual_lab[num] += weight
    if num != 9:
        continue
    tally("all nine separately", weight)

    # Exact joint degree-feasibility test: bitsets list all integral
    # unit-capacity flow solutions, not merely a feasible flow per cut.
    # Fix one A solution. For each edge take the union of B solutions
    # across its possible cuts, then intersect those unions across edges.
    constraints = sorted(opts.values(), key=len)
    njoint = nstrong = 0
    for ai, ar in enumerate(matrices[sa]):
        abit = 1 << ai
        bs = full[sb]
        for alternatives in constraints:
            union = 0
            for a, b in alternatives:
                if a & abit:
                    union |= b
            bs &= union
            if not bs:
                break
        for bi in bits(bs):
            njoint += 1
            br = transpose(matrices[sb][bi], 5)
            g = (tuple(ar[i] | ((1 << (5+i)) if i < 4 else 0) for i in I)
                 + tuple((br[i] << 5) | hrows[i] for i in I))
            passed = strong_checks(g)
            check_hist[passed] += 1
            if passed == 56:
                nstrong += 1
                if first_hit is None:
                    assert tuple(map(pc, g)) == (3,)*5 + (4,)*5
                    assert tuple(map(pc, transpose(g, 10))) == (4,)*5 + (3,)*5
                    first_hit = (g, certificate(g))
                    print("HIT: out-neighbor masks; (u,v,S,X) certificates:",
                          first_hit, flush=True)
    if njoint:
        tally("trees with all nine jointly", weight)
        tally("joint completions", weight, njoint)
    if nstrong:
        tally("trees with strong joint completion", weight)
        tally("strong joint completions", weight, nstrong)

print("cut templates (total,pure):", len(cuts), sum(c[-1] for c in cuts))
print("stage: S4 representatives / labelled (completion counts use representative trees before weighting)")
for key in ["trees", "reverse matching", "both degree matrices feasible",
            "all nine separately", "trees with all nine jointly", "joint completions",
            "trees with strong joint completion", "strong joint completions"]:
    print(key, rep[key], labelled[key])
print("number of separately witnessable heavy arcs: (rep trees, labelled trees)",
      {i: (individual_rep[i], individual_lab[i]) for i in range(10)})
print("56-deletion pass histogram on joint completions of representative trees:",
      sorted(check_hist.items()))
```
