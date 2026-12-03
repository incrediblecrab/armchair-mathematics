```python
from collections import defaultdict, Counter
from math import gcd, comb

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def mask_family(h):
    d = h // 2
    M = (1 << h) - 1
    units = [u for u in range(1, h) if gcd(u, h) == 1]

    def rot(x, j):
        return ((x << j) | (x >> (h-j))) & M

    def mul(x, u):
        return sum(1 << ((u*j) % h) for j in vertices(x))

    intra = []
    for a in range(1 << d):
        steps = {z % h for j in vertices(a) for z in (j+1, -j-1)}
        row = sum(1 << z for z in steps)
        intra.append([rot(row, i) for i in range(h)])

    perm = {}
    for u in units:
        perm[u] = []
        for a in range(1 << d):
            ds = [(u*(j+1)) % h for j in vertices(a)]
            perm[u].append(sum(1 << (min(x, h-x)-1) for x in ds))

    buckets = defaultdict(list)
    cross = {}
    seen = set()
    for c in range(1 << h):
        if c in seen:
            continue
        orbit, stab = set(), []
        for u in units:
            y = mul(c, u)
            shifts = {rot(y, i) for i in range(h)}
            orbit.update(shifts)
            if c in shifts:
                stab.append(u)
        seen.update(orbit)
        cross[c] = ([rot(c, i) << h for i in range(h)],
                    [rot(mul(c, -1), i) for i in range(h)])
        used = set()
        for a in range(1 << d):
            for b in range(a, 1 << d):
                if (a, b) in used:
                    continue
                pairs = {tuple(sorted((perm[u][a], perm[u][b]))) for u in stab}
                used.update(pairs)
                # Swapping layers and negating both coordinates preserves c.
                weight = len(orbit)*len(pairs)*(1 if a == b else 2)
                edges = h*(intra[a][0].bit_count() + intra[b][0].bit_count()
                           + 2*c.bit_count()) // 2
                buckets[edges].append((a, b, c, weight))
    assert sum(w for rows in buckets.values() for _, _, _, w in rows) == 1 << (2*d+h)
    return buckets, intra, cross

def clique(g, pool, t):
    if t == 1:
        return bool(pool)
    while pool.bit_count() >= t:
        b = pool & -pool
        pool ^= b
        if clique(g, pool & g[b.bit_length()-1], t-1):
            return True
    return False

def path4(g, pool):
    for b in vertices(pool):
        nb = g[b] & pool
        if nb.bit_count() < 2:
            continue
        for c in vertices(nb >> (b+1)):
            c += b+1
            left = nb ^ (1 << c)
            right = (g[c] & pool) ^ (1 << b)
            if not right or (left | right).bit_count() < 2:
                continue
            for a in vertices(left):
                ends = right & ~(1 << a)
                if ends:
                    return (a, b, c, (ends & -ends).bit_length()-1)
    return None

def copy_search(g, candidates, common, need, chosen):
    if common.bit_count() < need + 4:
        return None
    if need == 0:
        p = path4(g, common)
        return (tuple(vertices(chosen)), p) if p is not None else None
    while candidates.bit_count() >= need:
        bit = candidates & -candidates
        candidates ^= bit
        nb = g[bit.bit_length()-1]
        w = copy_search(g, candidates & nb, common & nb, need-1, chosen | bit)
        if w is not None:
            return w
    return None

def classify(h, s, a, b, c, intra, cross):
    up, down = cross[c]
    g = [x | y for x, y in zip(intra[a], up)]
    g += [(x << h) | y for x, y in zip(intra[b], down)]
    full = (1 << (2*h))-1
    reps = [(r, r+j) for r in (0, h) for j in range(1, h//2+1)]
    reps += [(0, h+j) for j in range(h)]
    missing = [(x, y, g[x] & g[y]) for x, y in reps if not (g[x] >> y) & 1]

    # Every edge of the target lies in a K_{s+2}. Thus the old common
    # neighborhood of each missing pair must already contain a K_s.
    if any(z.bit_count() < s for _, _, z in missing):
        return "few-common", None
    missing.sort(key=lambda triple: triple[2].bit_count())
    if any(not clique(g, z, s) for _, _, z in missing):
        return "no-common-clique", None

    # Translate one center to 0 or h only for the unmodified graph.
    for r in (0, h):
        if copy_search(g, g[r], g[r], s-1, 1 << r) is not None:
            return "base-copy", None

    witnesses = []
    for x, y, z in missing:
        bx, by = 1 << x, 1 << y
        g[x] |= by
        g[y] |= bx
        # Both endpoints must occur in a new copy, so every center
        # other than x,y must be adjacent to both.
        w = copy_search(g, z | bx | by, full, s, 0)
        g[x] ^= by
        g[y] ^= bx
        if w is None:
            return "failed-addition", None
        witnesses.append(((x, y), w))
    return "saturated", witnesses

for h in (9, 10, 11):
    buckets, intra, cross = mask_family(h)
    for s in (5, 7):
        m = 2*h-s
        rhs = comb(s, 2) + s*m + (m+3)//2
        under = Counter()
        best = None
        for e, rows in sorted(buckets.items()):
            for a, b, c, weight in rows:
                status, ws = classify(h, s, a, b, c, intra, cross)
                if e < rhs:
                    under[status] += weight
                if status == "saturated" and best is None:
                    best = (e, a, b, c, ws)
            if best is not None and e >= rhs-1:
                break
        assert sum(under.values()) == sum(
            w for e, rows in buckets.items() if e < rhs for _, _, _, w in rows)
        print("h,s,RHS:", h, s, rhs, "strict-budget raw triples:", dict(under),
              "minimum (edges,A,B,C):", best[:4] if best else None, flush=True)
        if best and best[0] < rhs:
            print("COUNTEREXAMPLE witnesses (0-based vertex = layer*h+i):",
                  best[4], flush=True)
```
