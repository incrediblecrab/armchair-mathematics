```python
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic

start = monotonic()

def mask(xs):
    return sum(1 << x for x in set(xs))

def submasks(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x

@lru_cache(None)
def progressions(n, k):
    out = set()
    for s in range(1, n):
        p = {(j * s) % n for j in range(k)}
        if len(p) == k:
            out.update(mask((x + t) % n for x in p) for t in range(n))
    return out

def skip_ap(n, D):
    d = mask(D)
    return (d in progressions(n, len(D)) or
            ((1 << n) - 1) ^ d in progressions(n, n - len(D)))

def solve(n, D, seeds, detail=False):
    blocks = [mask((d + t) % n for d in D) for t in range(n)]
    support = defaultdict(int)
    for t, block in enumerate(blocks):
        for x in submasks(block):
            support[x] |= 1 << t
    assert all(s in support for s in seeds)
    assert all(support[s] & support[u] for s in seeds for u in seeds)

    # Compatibility is intersection of GLOBAL translate signatures, even
    # when the vertices themselves are restricted by the anchor or seeds.
    groups = defaultdict(list)
    for x, sig in support.items():
        if all(sig & support[s] for s in seeds):
            groups[sig].append(x)
    stars = [sum(len(xs) for sig, xs in groups.items() if sig >> t & 1)
             for t in range(n)]
    t = max(range(n), key=stars.__getitem__)
    best = stars[t]
    witness = [sig for sig in groups if sig >> t & 1]
    # A clique containing a singleton signature lies entirely in one star.
    sigs = sorted((s for s in groups if s.bit_count() > 1),
                  key=lambda s: (-len(groups[s]), -s.bit_count(), s))
    W = [len(groups[s]) for s in sigs]
    adj = [sum(1 << j for j, u in enumerate(sigs) if i != j and s & u)
           for i, s in enumerate(sigs)]
    nodes = 0
    cap = 1 << len(D)

    def visit(P, chosen, weight):
        nonlocal nodes, best, witness
        nodes += 1
        if weight > best:
            best, witness = weight, [sigs[i] for i in chosen]
        if best > cap or not P:
            return
        if nodes % 2048 == 0 and (nodes >= 100000 or monotonic()-start > 260):
            raise TimeoutError
        order = []
        left, bound = P, 0
        while left:
            available, largest = left, 0
            while available:
                bit = available & -available
                i = bit.bit_length() - 1
                largest = max(largest, W[i])
                order.append((bit, i, bound + largest))
                left ^= bit
                available = (available ^ bit) & ~adj[i]
            bound += largest
        # Each color is independent: a clique takes at most its largest weight.
        for bit, i, prefix_bound in reversed(order):
            if weight + prefix_bound <= best or best > cap:
                return
            visit(P & adj[i], chosen + (i,), weight + W[i])
            P ^= bit

    try:
        visit((1 << len(sigs)) - 1, (), 0)
    except TimeoutError:
        print("UNRESOLVED", n, D, seeds, "lower", best, "nodes", nodes, flush=True)
        return None

    if detail or best > cap:
        xs = sorted(x for s in witness for x in groups[s])
        maximal = [x for x in xs if not any(x != y and x & ~y == 0 for y in xs)]
        closure = sorted({z for x in maximal for z in submasks(x)})
        assert len(xs) == best and len(closure) >= best
        assert all(any((x | y) & ~b == 0 for b in blocks)
                   for i, x in enumerate(closure) for y in closure[:i+1])
        print("DETAIL", n, D, "seed_masks", seeds,
              "vertices", sum(map(len, groups.values())), "signatures", len(groups),
              "best_star", max(stars), "size", best, "nodes", nodes,
              "maximal_omission_masks", maximal, "closure_size", len(closure),
              "verified_pairs", len(closure)*(len(closure)+1)//2, flush=True)
    if best > cap:
        print("COUNTEREXAMPLE: use complements of all submasks of the listed maximal masks.")
        raise SystemExit
    return best

def sweep(h, cases):
    counts, skipped, unfinished = Counter(), 0, 0
    by_n = Counter()
    for n, D in cases:
        if monotonic()-start > 255:
            print("SWEEP TIME LIMIT", h, "next", n, D)
            break
        if skip_ap(n, D):
            skipped += 1
            continue
        v = solve(n, D, [1])
        if v is None:
            unfinished += 1
        else:
            assert v == 1 << h
            counts[v] += 1
            by_n[n] += 1
    print("SWEEP", h, "optimum_counts", dict(counts), "solved_by_n", sorted(by_n.items()),
          "AP_skips", skipped, "unfinished", unfinished, flush=True)

six = lambda n,a: (0,1,2,3,4,a)
seven = lambda a,b: (0,1,2,a,a+1,b,b+1)
solve(17, six(17,8), [1], True)
sweep(6, ((n,six(n,a)) for n in range(8,41) for a in range(6,(n+4)//2+1)))

n,a,b = 17,4,10
D = seven(a,b)
solve(n,D,[mask([(-i)%n,(1-i)%n]) for i in (0,a,b)],True)
solve(n,D,[1],True)
sweep(7, ((n,seven(a,b)) for n in range(10,31)
          for a in range(4,n-5) for b in range(a+3,n-2) if a+b <= n+1))
print("elapsed_seconds", round(monotonic()-start,2))
```
