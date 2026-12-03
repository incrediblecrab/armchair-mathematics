```python
from collections import Counter, defaultdict
from itertools import combinations, product

I = range(4)
w = (2, 2, 1, 1)
groups = ((0, 1), (2, 3), (4,), (5,))
blocks = tuple(product(I, repeat=2))
internal = tuple((i, j) for i, j in blocks if i != j)

def degrees(B):
    out, inc = [0]*4, [0]*4
    for i, j in B:
        out[i] += w[j]
        inc[j] += w[i]
    return tuple(out), tuple(inc)

def expand(B, tail_offset=0, head_offset=0):
    return [(u+tail_offset, v+head_offset) for i, j in B
            for u in groups[i] for v in groups[j]]

def supports(options):
    for r in range(len(options)+1):
        yield from combinations(options, r)

# Heavy blocks are indexed (Y class, X class).
single = (2, 3)
core = set(product(single, repeat=2))
trees = []
for missing in core:
    for a, b, c, d in product(single, repeat=4):
        trees.append(tuple(sorted((core-{missing}) |
                                  {(0,a), (1,b), (c,0), (d,1)})))
assert len(set(trees)) == len(trees)
eligible_trees = [H for H in trees if max(sum(degrees(H), ())) <= 4]
print("labeled heavy trees, degree-capped trees:", len(trees), len(eligible_trees))

forward = []
budget = Counter()
matching = Counter()
types = Counter()
min_cover_cost = None
for F in supports(blocks):
    q = sum(w[i]*w[j] for i,j in F)
    if {0,1} <= {i for i,j in F} and {0,1} <= {j for i,j in F}:
        min_cover_cost = q if min_cover_cost is None else min(min_cover_cost, q)
    if q > 5:
        continue
    budget[q] += 1
    if not any(len({u for u,v in M}) == len({v for u,v in M}) == 3
               for M in combinations(expand(F), 3)):
        continue
    matching[q] += 1
    if q == 5:
        forward.append(F)
        types[tuple(sorted((w[i], w[j]) for i,j in F))] += 1
print("forward supports for q=0..5:", [budget[q] for q in range(6)])
print("with a three-matching:", [matching[q] for q in range(6)])
print("q=5 matching-support types (tail size, head size):", dict(types))
print("minimum forward cost touching both X doubleton tails and both Y doubleton heads:",
      min_cover_cost)

by_degree = defaultdict(list)
for B in supports(internal):
    by_degree[degrees(B)].append(B)

def residual(target, used):
    return tuple(target-a for a in used)

def reached(rows, u, allowed):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

V = (1 << 12)-1
deletions = [(S, V ^ sum(1 << v for v in S))
             for r in range(3) for S in combinations(range(12), r)]
assert len(deletions) == 79
stats = Counter()
private_hist = Counter()
for H in eligible_trees:
    ho, hi = degrees(H)
    for F in forward:
        fo, fi = degrees(F)
        # X: out=3, in=4; Y: out=4, in=3. All sums are per vertex.
        xs = by_degree.get((residual(3, fo), residual(4, hi)), ())
        ys = by_degree.get((residual(4, ho), residual(3, fi)), ())
        stats["pairs"] += 1
        stats["X feasible"] += bool(xs)
        stats["Y feasible"] += bool(ys)
        stats["jointly feasible"] += bool(xs and ys)
        for A, B in product(xs, ys):
            stats["degree completions"] += 1
            rows = [0]*12
            heavy_arcs = expand(H, 6, 0)
            for u,v in expand(A) + expand(B,6,6) + expand(F,0,6) + heavy_arcs:
                rows[u] |= 1 << v
            if not all(reached(rows,u,allowed) == allowed
                       for S,allowed in deletions for u in range(12) if allowed >> u & 1):
                continue
            stats["strong completions"] += 1
            cuts = {}
            for u,v in heavy_arcs:
                rows[u] ^= 1 << v
                for S,allowed in deletions:
                    if u in S or v in S:
                        continue
                    P = reached(rows,u,allowed)
                    if not (P >> v & 1):
                        cuts[u,v] = (S, tuple(i for i in range(12) if P >> i & 1))
                        break
                rows[u] ^= 1 << v
            private_hist[len(cuts)] += 1
            if len(cuts) == 11:
                print("counterexample rows:", rows, "successful deletions:",
                      [S for S,_ in deletions], "private cuts (S,P):", cuts)
print({k: stats[k] for k in ("pairs", "X feasible", "Y feasible", "jointly feasible",
                             "degree completions", "strong completions")})
print("private-heavy histogram:", dict(private_hist),
      "maximum in one strong completion:", max(private_hist, default=None))
```
