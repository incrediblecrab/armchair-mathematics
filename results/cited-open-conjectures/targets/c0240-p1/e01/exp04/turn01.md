```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from time import monotonic

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, t, n):
    t %= n
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def norm(x, n):
    return min(rot(x, -i, n) for i in bits(x))

def representatives(n):
    raw = set()
    def add(seq, d):
        s = {i % n for i in seq}
        if len(s) == d:
            raw.add(sum(1 << i for i in s))
    for a, b, c in combinations(range(1, (n - 1)//2 + 1), 3):
        add((a, -a, b, -b, c, -c), 6)
    for a in range(n):
        add((0, 1, 3, a, a+1, a+3), 6)
        for b in range(n):
            add((0, 1, 2, a, a+1, b), 6)
            add((0, 1, 2, a, a+b, a+2*b, a+3*b), 7)
    todo = {norm(x, n) for x in raw}
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    while todo:
        x = min(todo)
        pts = tuple(bits(x))
        for u in units:
            todo.discard(norm(sum(1 << ((u*i) % n) for i in pts), n))
        yield x

class Limit(Exception):
    pass

def weighted_clique(groups, target, deadline, stats):
    # Equal placement masks can all be taken together. Distinct groups
    # are compatible exactly when their placement masks intersect.
    ps = sorted(groups, key=lambda p: (-len(groups[p]), p))
    w = [len(groups[p]) for p in ps]
    adj = [sum(1 << j for j, q in enumerate(ps) if j != i and p & q)
           for i, p in enumerate(ps)]
    def visit(live, need):
        stats["color_nodes"] += 1
        if monotonic() > deadline:
            raise Limit
        order, ub, base = [], [], 0
        left = live
        while left:
            avail, largest = left, 0
            while avail:
                b = avail & -avail
                i = b.bit_length() - 1
                left ^= b
                avail = (avail ^ b) & ~adj[i]
                largest = max(largest, w[i])
                order.append(i)
                ub.append(base + largest)
            base += largest
        for i, bound in zip(reversed(order), reversed(ub)):
            if bound < need:
                break
            if w[i] >= need:
                return [i]
            live ^= 1 << i
            child = live & adj[i]
            if child:
                ans = visit(child, need - w[i])
                if ans is not None:
                    return [i] + ans
        return None
    ans = visit((1 << len(ps)) - 1, target)
    if ans is not None:
        return [h for i in ans for h in groups[ps[i]]]

def test(n, D, stats, budget):
    d = D.bit_count()
    target = (1 << d) + 1
    blocks = [D]
    for t in range(1, n):
        q = rot(D, t, n)
        if q == D:
            break
        blocks.append(q)
    period = len(blocks)
    full = (1 << period) - 1
    inc = [sum(1 << t for t, q in enumerate(blocks) if q >> i & 1)
           for i in range(n)]

    # Every singleton-only family has at most 1+|D-D| holes.
    pts = tuple(bits(D))
    assert 1 + len({(i-j) % n for i in pts for j in pts}) < target

    # A uniquely placed hole confines the entire family to one block.
    local = [(0, full)]
    for i in pts:
        local += [(h | (1 << i), p & inc[i]) for h, p in local]
    local = [(h, p, p.bit_count(), h.bit_count())
             for h, p in local if p.bit_count() >= 2]
    # Among holes in a putative violation choose one with fewest placements,
    # breaking ties by largest size. It has size >=2: singletons have the
    # maximum possible placement count. Translate it into D. Using the
    # entire anchor rather than just two of its points only tightens the graph.
    seen = set()
    for h, p, r, k in local:
        if k < 2:
            continue
        key = norm(h, n)
        if key in seen:
            continue
        seen.add(key)
        stats["anchors"] += 1
        eligible = [(v, q) for v, q, s, j in local if s > r or (s == r and j <= k)]
        if r * len(eligible) < target:
            continue
        candidates = {}
        for t in bits(p):
            for v, q in eligible:
                candidates[rot(v, t, n)] = rot(q, t, period)
        stats["max_vertices"] = max(stats["max_vertices"], len(candidates))
        if len(candidates) < target:
            continue
        stats["graphs"] += 1
        groups = defaultdict(list)
        for v, q in candidates.items():
            groups[q].append(v)
        ans = weighted_clique(groups, target, budget, stats)
        if ans is not None:
            H = sorted(ans[:target])
            assert len(set(H)) == target
            U = (1 << n) - 1
            F = [U ^ v for v in H]
            B = U ^ D
            translates = [rot(B, t, n) for t in range(n)]
            hist = Counter()
            for i, x in enumerate(F):
                for y in F[:i+1]:
                    count = sum((x & y & b) == b for b in translates)
                    assert count > 0
                    hist[count] += 1
            print("COUNTEREXAMPLE n,D,B:", n, pts, tuple(bits(B)),
                  "hole bitmasks:", H, "witness-count histogram:", sorted(hist.items()),
                  flush=True)
            return True
    return False

def run():
    start = monotonic()
    totals = {d: Counter() for d in (6, 7)}
    hard = []
    last = 5
    for n in range(6, 81):
        for D in representatives(n):
            if monotonic() - start > 240:
                print("TIME STOP; last complete n:", last, "partial n:", n)
                print("totals including partial n:", totals, "unresolved:", hard)
                return
            stats = totals[D.bit_count()]
            stats["classes"] += 1
            try:
                if test(n, D, stats, min(start + 245, monotonic() + 2.5)):
                    return
            except Limit:
                hard.append((n, tuple(bits(D))))
                stats["unresolved"] += 1
            else:
                stats["exact_no_gain"] += 1
        last = n
        if n % 10 == 0:
            print("through n =", n, {d: dict(v) for d, v in totals.items()},
                  "seconds", round(monotonic()-start, 1), flush=True)
    print("COMPLETE through", last, "totals:", totals, "unresolved:", hard)

run()
```
