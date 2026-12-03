```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import numpy as np
from scipy.optimize import linear_sum_assignment

# Exhaust the bipartite graphs that could admit a valid cost-zero matching
# for k=3 at n=8,9. Unlike fixing a digraph, test all pairings of each B.
k = 3

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(rows, width):
    return tuple(sum(1 << i for i, row in enumerate(rows) if row & (1 << j))
                 for j in range(width))

def necessary_shapes(n):
    shapes = []
    # a,b = numbers of low left/right vertices. Transposition permits a<=b.
    # A zero-cost matching has p high-high pairs and no low-low pairs.
    for a in range(k + 1, n + 1):
        for b in range(a, n - a + 1):
            p, r, c = n-a-b, n-a, n-b
            # q = number of low-low edges; h = number of high-high edges in B.
            # Expansion of the full low-left set gives q >= k-p.
            # The heavy forest omits precisely the p matched high-high edges.
            for q in range(max(0, k-p), (k+1)*a + 1):
                hmin = max((k+2)*r-(k+1)*b+q, (k+2)*c-(k+1)*a+q, 0)
                for h in range(hmin, min(r*c, r+c-1+p)+1):
                    shapes.append((a,b,p,q,h))
    return shapes

def setup(n):
    full = (1 << n) - 1
    sub = [1] * (full + 1)
    levels = [0] * (n-k)
    for u in range(1, full+1):
        b = u & -u
        z = sub[u ^ b]
        sub[u] = z | (z << b)
        slack = n-k-u.bit_count()
        if slack >= 0:
            levels[slack] |= 1 << u
    for s in range(1, len(levels)):
        levels[s] |= levels[s-1]
    return full, sub, levels

def add_columns(cols, levels, full, sub):
    levels = levels.copy()
    for col in cols:
        absent = sub[full ^ col]
        if absent & levels[0]:
            return None
        for s in range(len(levels)-1):
            levels[s] |= levels[s+1] & absent
    return levels

def crossblocks(b, a):
    # b low vertices each have degree 4, with one low-low edge on each
    # of the first three. Break independent high-vertex relabeling by
    # sorting the a incidence masks. No ordering of the low vertices needed.
    opts = [tuple(x for x in range(1 << a) if x.bit_count() == d) for d in (3,4)]
    for masks in product(*(opts[int(i >= 3)] for i in range(b))):
        trans = transpose(masks, a)
        if tuple(sorted(trans)) == trans:
            yield masks, trans

def all_heavy_trees(r, c):
    by_row_degrees = defaultdict(list)
    by_degree = [tuple(x for x in range(1, 1 << c) if x.bit_count() == d)
                 for d in range(c+1)]
    for deg in product(range(1, c+1), repeat=r):
        if sum(deg) != r+c-1:
            continue
        for rows in product(*(by_degree[d] for d in deg)):
            reach = 1
            while True:
                z = reach
                for row in rows:
                    if row & reach:
                        z |= row
                if z == reach:
                    break
                reach = z
            if reach != (1 << c)-1:
                continue
            cols = transpose(rows, c)
            by_row_degrees[deg].append((rows, cols, tuple(x.bit_count() for x in cols)))
    assert sum(map(len, by_row_degrees.values())) == r**(c-1) * c**(r-1)
    return by_row_degrees

def solve_pairing(rows, cols, tight, full, sub):
    n = len(rows)
    forced = [0]*n
    used = 0
    for j,col in enumerate(cols):
        absent = sub[full ^ col]
        for i in bits(col):
            if tight & (absent << (1 << i)):
                continue
            if forced[i] or used & (1 << j):
                return "forced_conflict", None
            forced[i] = 1 << j
            used |= 1 << j
    allowed = [forced[i] or (rows[i] & ~used) for i in range(n)]
    cost = np.array([[int(rows[i].bit_count() == cols[j].bit_count() == k+1)
                      if allowed[i] & (1 << j) else n+1 for j in range(n)]
                     for i in range(n)])
    _, m = linear_sum_assignment(cost)
    val = sum(int(cost[i,j]) for i,j in enumerate(m))
    if val > n:
        return "no_extension", None
    return val, tuple(map(int,m))

def audit(rows, m, val):
    n = len(rows)
    full = (1 << n)-1
    out = tuple(sum(1 << h for h in range(n) if i != h and rows[i] & (1 << m[h]))
                for i in range(n))
    inc = transpose(out, n)
    kk = tuple(i for i in range(n) if out[i].bit_count() == inc[i].bit_count() == k)
    assert len(kk) == val
    checks = 0
    for s in range(full+1):
        if s.bit_count() >= k:
            continue
        live = full ^ s
        for adj in (out,inc):
            seen = live & -live
            front = seen
            while front:
                z = 0
                for i in bits(front):
                    z |= adj[i]
                front = z & live & ~seen
                seen |= front
            assert seen == live
        checks += 1
    N = [0]*(full+1)
    cert = {}
    for u in range(1,full+1):
        bit = u & -u
        N[u] = N[u ^ bit] | out[bit.bit_length()-1]
        outside = N[u] & ~u
        if outside.bit_count() == k:
            for h in bits(outside):
                tails = inc[h] & u
                if tails.bit_count() == 1:
                    cert[tails.bit_length()-1,h] = (u, outside ^ (1 << h))
    assert len(cert) == sum(row.bit_count() for row in out)
    for (i,h),(u,s) in cert.items():
        assert s.bit_count() == k-1 and not (s & u) and not ((s | u) & (1 << h))
        assert [(a,b) for a in bits(u) for b in bits(out[a] & ~(u|s))] == [(i,h)]
    return dict(rows=rows, M=m, out=out, kk=kk, deletion_sets=checks,
                certified_arcs=len(cert)), cert

for n in (8,9):
    shapes = necessary_shapes(n)
    print("SHAPES", n, "(lowL,lowR,matchedHH,edgesLL,edgesHH)", shapes, flush=True)
    b = n-4
    assert shapes == [(4,b,0,3,b+3)]
    # For q=3, expansion forces the three low-low edges to be a matching:
    # all four low left vertices must reach three distinct low right vertices;
    # after removing any one low left vertex, at least two must still be reached.
    # Relabel those three edges (0,0),(1,1),(2,2). High-high is a tree.
    full, sub, initial = setup(n)
    Alist = list(crossblocks(4,4))
    Clist = list(crossblocks(b,b))
    trees = all_heavy_trees(b,4)
    @lru_cache(None)
    def eligible_trees(row_degrees, col_floors):
        return [(tr,tc) for tr,tc,cd in trees.get(row_degrees, ())
                if all(d >= f for d,f in zip(cd,col_floors))]
    stages, optima = Counter(), Counter()
    best = None
    for C,CT in Clist:
        lowcols = tuple((x << 4) | ((1 << j) if j < 3 else 0) for j,x in enumerate(C))
        prefix = add_columns(lowcols, initial, full, sub)
        # Equality in the high-left edge count means every high left has degree 5.
        rd = tuple(5-x.bit_count() for x in CT)
        for A,AT in Alist:
            lowrows = tuple((x << b) | ((1 << i) if i < 3 else 0) for i,x in enumerate(A))
            cdmin = tuple(5-x.bit_count() for x in AT)
            candidates = eligible_trees(rd, cdmin)
            stages["degree_and_tree"] += len(candidates)
            if prefix is None:
                continue
            for tr,tc in candidates:
                highcols = tuple((x << 4) | y for x,y in zip(tc,AT))
                levels = add_columns(highcols, prefix, full, sub)
                if levels is None:
                    continue
                stages["expanders"] += 1
                rows = lowrows + tuple((x << b) | y for x,y in zip(tr,CT))
                cols = lowcols + highcols
                assert transpose(rows, n) == cols
                val,m = solve_pairing(rows, cols, levels[0], full, sub)
                if m is None:
                    stages[val] += 1
                    continue
                optima[val] += 1
                if best is None or val < best[0]:
                    best = (val, rows, m)
                if not val:
                    data,cert = audit(rows,m,val)
                    print("ZERO", n, data, "arc_certificates_i_h_U_S",
                          [(i,h,u,s) for (i,h),(u,s) in sorted(cert.items())], flush=True)
                    raise SystemExit
    assert stages["expanders"] == sum(optima.values()) + stages["forced_conflict"] + stages["no_extension"]
    print("EXHAUSTED", n, "crossblock_counts", (len(Alist),len(Clist)),
          "counts_after_symmetry_breaking_not_isoclasses", dict(stages),
          "feasible_minimum_cost_histogram", sorted(optima.items()), flush=True)
    if best is not None:
        val,rows,m = best
        data,_ = audit(rows,m,val)
        print("BEST", n, val, data, flush=True)
    eligible_trees.cache_clear()
```
