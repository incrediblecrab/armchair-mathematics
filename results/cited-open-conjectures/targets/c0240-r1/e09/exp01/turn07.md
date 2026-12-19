```python
from itertools import combinations
from math import gcd
from collections import Counter
from hashlib import sha256
from random import Random

# Close the small-order boundary skipped in turns 1, 2 and 4 without
# relying on the aggregate research log. A three-sum-preserving injection
# preserves each common nonzero difference of six ordered point pairs.
# Thus every small image needed for the nine-point overlap sweep occurs
# here, including images where the step has become a period.
def rot(x, s, n):
    return ((x << s) & ((1 << n) - 1)) | (x >> (n - s))

def rank(vs):
    piv = {}
    for v in vs:
        while v:
            j = v.bit_length()
            if j not in piv:
                piv[j] = v
                break
            v ^= piv[j]
    return len(piv)

def cyclic_matrices(n, d):
    out = []
    for low in range(1, 1 << d, 2):
        poly = (1 << d) | low
        cols, x = [], 1
        for _ in range(n):
            cols.append(x)
            x <<= 1
            if x >> d:
                x ^= poly
        if x == 1:
            out.append(tuple(cols))
    return out

def make_tools(d):
    Q = 1 << d
    allv = (1 << Q) - 1
    swaps = []
    for i in range(d):
        s = 1 << i
        lo = sum(1 << v for v in range(Q) if not v & s)
        swaps.append((s, lo))
    operations = [[swaps[i] for i in range(d) if v >> i & 1] for v in range(Q)]
    subspaces = [1]
    for i in range(d):
        subspaces += [t | (t << (1 << i)) for t in subspaces]
    return allv, operations, subspaces

def general_matrix(n, D, hosts, tools, seed, attempts):
    d = len(D)
    allv, operations, subspaces = tools
    inc = [[i for i, H in enumerate(hosts) if x in H] for x in range(n)]
    fixed = {x: 1 << i for i, x in enumerate(D)}
    init = [subspaces[sum(fixed.get(x, 0) for x in H)] for H in hosts]
    order = [x for x in range(n) if x not in fixed]
    rng = Random(seed)
    for _ in range(attempts):
        rng.shuffle(order)
        span = init[:]
        cols = [fixed.get(x, 0) for x in range(n)]
        for x in order:
            bad = 0
            for i in inc[x]:
                bad |= span[i]
            ok = allv ^ bad
            if not ok:
                break
            t = ok >> rng.randrange(1 << d)
            # Sample by a random cyclic start; use original indices.
            if t:
                offset = ok.bit_length() - t.bit_length()
                v = offset + (t & -t).bit_length() - 1
            else:
                v = (ok & -ok).bit_length() - 1
            assert not (bad >> v & 1)
            cols[x] = v
            for i in inc[x]:
                z = span[i]
                for s, lo in operations[v]:
                    z = ((z & lo) << s) | ((z >> s) & lo)
                span[i] |= z
        else:
            return tuple(cols)
    return None

d = 9
tools = make_tools(d)
digest = sha256()
total = Counter()
fail = []
for n in range(9, 25):
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    cyclic = cyclic_matrices(n, d)
    seen = set()
    stats = Counter()
    for tail in combinations(range(1, n), d - 1):
        D = (0,) + tail
        M = 1 + sum(1 << x for x in tail)
        if M in seen:
            continue
        for u in units:
            E = tuple(u*x % n for x in D)
            V = sum(1 << x for x in E)
            seen.update(rot(V, (-a) % n, n) for a in E)
        stats["all affine classes"] += 1
        overlap = max((M & rot(M, s, n)).bit_count() for s in range(1, n))
        if overlap < 6:
            continue
        stats["overlap " + str(overlap)] += 1
        H = sorted({tuple(sorted((x+s) % n for x in D)) for s in range(n)})
        cols = next((C for C in cyclic if rank(C[x] for x in D) == d), None)
        if cols is not None:
            stats["cyclic certificates"] += 1
        else:
            cols = general_matrix(n, D, H, tools, (1 << n) + M, 256)
            if cols is None:
                fail.append((n, D))
                continue
            stats["other certificates"] += 1
        assert all(rank(cols[x] for x in h) == d for h in H)
        stats["host ranks checked"] += len(H)
        digest.update((repr((n, D, cols)) + "\n").encode())
    # Independent coverage check on the normalized labeled ground sets.
    from math import comb
    assert len(seen) == comb(n-1, d-1)
    total.update(stats)
    print(n, dict(stats), flush=True)
print("totals", dict(total), "uncertified", len(fail), fail[:30],
      "certificate SHA256", digest.hexdigest(), flush=True)
```
