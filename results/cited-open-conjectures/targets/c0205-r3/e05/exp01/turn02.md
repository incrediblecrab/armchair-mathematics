```python
from itertools import combinations, product
from collections import Counter

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def shared_head_test(n):
    # Root 0, common head 1, tails 2 and 3. Test whether both witnesses
    # can put 0 on the tail shore in the SAME completed graph.
    full = (1 << n) - 1
    def cuts(u, other):
        fixed = (1 << 0) | (1 << u)
        free = full ^ (fixed | (1 << 1))
        for k in range(3):
            for sep in combinations(bits(free), k):
                S = sum(1 << i for i in sep)
                opt = free & ~S & ~(1 << other)
                X = opt
                while True:
                    U = fixed | X
                    W = full ^ (U | S)
                    rows = [full ^ (1 << i) for i in range(n)]
                    for i in bits(U):
                        rows[i] &= ~W
                    rows[u] |= 1 << 1
                    yield U, tuple(rows)
                    if not X:
                        break
                    X = (X - 1) & opt

    def boundary(rows, X):
        out = 0
        for i in bits(X):
            out |= rows[i]
        return out & ~X

    tally = Counter()
    left, right = list(cuts(2, 3)), list(cuts(3, 2))
    for (U, P), (T, Q) in product(left, right):
        # The largest simple digraph compatible with both sole crossings.
        # Removing any further arcs cannot fix a failed connectivity test.
        rows = tuple(p & q for p, q in zip(P, Q))
        if sum((r >> 1) & 1 for r in rows) < 4:
            tally["head not heavy"] += 1
            continue
        I, J = U & T, U | T
        S = boundary(rows, I)
        if S.bit_count() <= 2 and full & ~(I | S):
            tally["intersection cut"] += 1
            continue
        S = boundary(rows, J) | (1 << 1)
        if S.bit_count() <= 2 and full & ~(J | S):
            tally["union cut including head"] += 1
            continue
        tally["not excluded"] += 1
    print("shared-head test", n, "cut pairs", len(left)*len(right),
          dict(tally), flush=True)
    assert tally["not excluded"] == 0
    # Arc reversal gives the corresponding shared-tail test.

def triples(k):
    return [(a, b, k-a-b) for a in range(k+1) for b in range(k-a+1)]

def profiles(n, overlap):
    # A = outdegree 3 only, B = indegree 3 only, T = high on both sides.
    # Within each root-contact cell only the three role counts matter here.
    sizes = [overlap, 3-overlap, 3-overlap, n-7+overlap]
    tally = Counter()
    before = set()
    for cells in product(*(triples(k) for k in sizes)):
        both, to_z, from_z, neither = cells
        a, b, t = map(sum, zip(*cells))
        r, s = b+t, a+t
        qz = both[0] + to_z[0] + both[1] + from_z[1]

        # A heavy witness with z in U consumes its head's slot; one
        # with z in W consumes its tail's slot. The preceding test
        # proves no slot is usable twice. z->v blocks head v's slot;
        # u->z blocks tail u's slot by the sole-crossing requirement.
        blocked = 6 - qz
        hmax = min(r+s-blocked, r*s-t)
        mmin = 3*n + max(r, s)
        tally["profiles"] += 1
        passed_degrees = passed_cut = False
        for q in range(a*b+1):  # nonroot A->B arcs
            # m = 3|A+z| + 3|B+z| + h - (q+qz).
            hmin = max(0, mmin-3*(a+b+2)+q+qz)
            if hmin > hmax:
                continue
            passed_degrees = True
            before.add((a,b,t,q))
            # Delete z, T, and the tails of all q arcs. The surviving
            # A cannot reach B. The head-cover version is symmetric.
            if 1+t+q <= 2 and ((a > q and b > 0) or (b > q and a > 0)):
                continue
            passed_cut = True
        tally["pass slot and degree counts"] += passed_degrees
        tally["also pass connectivity cut"] += passed_cut
    print("n,overlap", (n,overlap), dict(tally),
          "pre-cut (a,b,t,q)", sorted(before), flush=True)

for n in (8, 9, 10):
    shared_head_test(n)
    for overlap in range(4):
        profiles(n, overlap)
```
