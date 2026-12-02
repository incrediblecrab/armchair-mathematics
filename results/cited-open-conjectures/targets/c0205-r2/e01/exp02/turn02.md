```python
from collections import Counter
from itertools import combinations
from random import Random

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(rows):
    cols = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in bits(row):
            cols[j] |= 1 << i
    return cols

def prune(rows, k, order):
    n = len(rows)
    full = (1 << n) - 1
    cap = n - k - 1
    missing = [full ^ r for r in rows]
    cols = transpose(missing)

    # Deleting ij fails expansion iff it completes a missing rectangle
    # containing ij whose two side sizes sum to n-k+1. After fixing i,j,
    # seek the other cap vertices by enumerating subsets of the left side.
    def rectangle(A, B, need):
        a, b = A.bit_count(), B.bit_count()
        if max(a, b) >= need:
            return True
        if a + b < need:
            return False
        x = A & -A
        rest = A ^ x
        common = B & missing[x.bit_length() - 1]
        return (rectangle(rest, common, need - 1) or
                (common != B and rectangle(rest, B, need)))

    for i, j in order:
        A, B = cols[j], missing[i]
        if not rectangle(A, B, cap):
            missing[i] |= 1 << j
            cols[j] |= 1 << i
    return tuple(full ^ r for r in missing)

def matching(rows, k):
    n = len(rows)
    hi = sum(1 << j for j, c in enumerate(transpose(rows)) if c.bit_count() > k+1)
    allowed = [r if r.bit_count() > k+1 else r & hi for r in rows]
    owner = [-1] * n

    def augment(i):
        for j in bits(allowed[i]):
            if not seen[j]:
                seen[j] = True
                if owner[j] < 0 or augment(owner[j]):
                    owner[j] = i
                    return True
        return False

    for i in range(n):
        seen = [False] * n
        augment(i)
    d = owner.count(-1)
    U = sum(1 << i for i in set(range(n)) - set(owner))
    while True:
        V = 0
        for i in bits(U):
            V |= allowed[i]
        W = U
        for j in bits(V):
            assert owner[j] >= 0
            W |= 1 << owner[j]
        if W == U:
            break
        U = W
    assert U.bit_count() - V.bit_count() == d
    return d, U, V, owner

def audit(rows, k):
    n = len(rows)
    unwitnessed = list(rows)
    for U in range(1, 1 << n):
        s = U.bit_count()
        if s > n-k:
            continue
        union = repeated = 0
        for i in bits(U):
            repeated |= union & rows[i]
            union |= rows[i]
        assert union.bit_count() >= s+k
        if union.bit_count() == s+k:
            private = union & ~repeated
            for i in bits(U):
                unwitnessed[i] &= ~private
    assert not any(unwitnessed)

def direct_certificate(rows, k, owner):
    n = len(rows)
    full = (1 << n) - 1
    D = [sum(1 << owner[j] for j in bits(row) if owner[j] != i)
         for i, row in enumerate(rows)]
    T = transpose(D)
    pairs = [(r.bit_count(), t.bit_count()) for r, t in zip(D, T)]
    assert (k, k) not in pairs
    cuts = [(full ^ sum(1 << v for v in S)) for s in range(k)
            for S in combinations(range(n), s)]

    def reach(adj, live, source):
        reached = frontier = source
        while frontier:
            nxt = 0
            for i in bits(frontier):
                nxt |= adj[i]
            frontier = nxt & live & ~reached
            reached |= frontier
        return reached

    for live in cuts:
        root = live & -live
        assert reach(D, live, root) == reach(T, live, root) == live
    witnesses = []
    for i, r in enumerate(D):
        for j in bits(r):
            D[i] ^= 1 << j
            live = next(live for live in cuts if live & (1 << i) and live & (1 << j)
                        and not reach(D, live, 1 << i) & (1 << j))
            witnesses.append((i, j, full ^ live))
            D[i] = r
    print("CERTIFIED: k,n,G rows,right-to-left matching,D rows,(out,in),"
          " number of connected vertex deletions,(tail,head,separator mask):",
          k, n, rows, owner, D, pairs, len(cuts), witnesses, flush=True)

def search(k, n):
    rng = Random(26014979 + 100*k + n)
    full = (1 << n) - 1
    complete = (full,) * n
    edges = [(i,j) for i in range(n) for j in range(n)]
    hist = Counter()
    best = None
    for chain in range(12):
        rng.shuffle(edges)
        if chain % 3 == 2 and best:
            current = best[1]
        else:
            current = prune(complete, k, edges)
        d = matching(current, k)[0]
        hist[d] += 1
        if best is None or d < best[0]:
            best = d, current
        for step in range(130):
            if best[0] == 0:
                break
            # This is still a deletion order on K_{n,n}: first delete all
            # edges outside the enriched graph, a supergraph of current.
            enriched = list(current)
            old = [(i, j) for i, r in enumerate(current) for j in bits(r)]
            absent = [(i, j) for i, r in enumerate(current) for j in bits(full ^ r)]
            added = rng.sample(absent, min(len(absent), rng.choice((2, 4, n, 2*n))))
            if step % 5 == 0:
                x, y = rng.randrange(n), rng.randrange(n)
                added = [(i,j) for i,j in absent if i == x or j == y]
            for i,j in added:
                enriched[i] |= 1 << j
            rng.shuffle(old)
            rng.shuffle(added)
            split = rng.randrange(len(old)+1)
            suffix = old[split:] + added
            rng.shuffle(suffix)
            proposal = prune(enriched, k, old[:split] + suffix)
            e = matching(proposal, k)[0]
            hist[e] += 1
            if e < best[0]:
                best = e, proposal
            if e <= d or (e == d+1 and rng.randrange(12) == 0):
                current, d = proposal, e
        if best[0] == 0:
            break

    d, rows = best
    audit(rows, k)
    _, U, V, owner = matching(rows, k)
    print("k,n,trials,min_deficit,attainments:", k, n, sum(hist.values()), d, hist[d],
          flush=True)
    if d == 0:
        direct_certificate(rows, k, owner)
    return d, rows, U, V, owner

def main():
    for k in (3, 4, 2):
        closest = None
        for n in range(2*k+2, 15):
            point = search(k, n)
            if closest is None or point[0] < closest[0]:
                closest = point
            if point[0] == 0:
                return
        print("BEST k,deficit,G row masks,Hall U,Hall N(U),right-to-left matching:",
              k, *closest, flush=True)

main()
```
