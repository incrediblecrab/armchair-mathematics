```python
from itertools import combinations, product
from collections import Counter
from math import factorial

def closure(rows, live):
    r = [(a | (1 << i)) & live if live >> i & 1 else 0
         for i, a in enumerate(rows)]
    for j in range(len(r)):
        for i in range(len(r)):
            if r[i] >> j & 1:
                r[i] |= r[j]
    return r

def search_by_cuts(k):
    m = k + 2
    V = range(m)
    full = (1 << m) - 1
    E = (1 << k) - 1
    ports = [I for I in range(full + 1) if I.bit_count() == k]
    damage = [S for S in range(full + 1) if S.bit_count() < k]
    groups = {(I, z): list(combinations([i for i in V if I >> i & 1], z))
              for I in ports for z in range(1, k + 1)}
    cuts = []
    for S in damage:
        live = full ^ S
        budget = k - 1 - S.bit_count()
        P = live
        while True:
            Q = live ^ P
            mask = sum(Q << (m*i) for i in V if P >> i & 1)
            exit_poor = bool(P) and (P & E).bit_count() <= budget
            entry_poor = sum(1 << j for j, I in enumerate(ports)
                             if Q and (Q & I).bit_count() <= budget)
            cuts.append((mask, exit_poor, entry_poor))
            if not P:
                break
            P = (P - 1) & live

    options = [[a for a in range(full + 1) if not (a >> i & 1)
                and a.bit_count() + (i < k) >= k] for i in V]
    degree, strong, ties = Counter(), Counter(), Counter()
    best = {2: 1000, 3: 1000}
    matrices = local_pairs = rectangle_checks = 0
    for A in product(*options):
        matrices += 1
        od = [A[i].bit_count() + (i < k) for i in V]
        ind = [sum(a >> i & 1 for a in A) for i in V]
        eligible = sum(1 << j for j, I in enumerate(ports) if all(
            ind[i] + (I >> i & 1) >= k + (od[i] == k) for i in V))
        if not eligible:
            continue
        for L in (2, 3):
            degree[L] += (eligible.bit_count() * factorial(k)) ** L

        arcs = sum(a << (m*i) for i, a in enumerate(A))
        critical_all = 0
        conditional = []
        for mask, exit_poor, entry_poor in cuts:
            crossing = arcs & mask
            if not crossing:
                eligible = 0 if exit_poor else eligible & ~entry_poor
                if not eligible:
                    break
            elif not (crossing & (crossing - 1)):
                if exit_poor:
                    critical_all |= crossing
                elif entry_poor & eligible:
                    conditional.append((crossing, entry_poor))
        if not eligible:
            continue

        good = [(j, I) for j, I in enumerate(ports) if eligible >> j & 1]
        local_pairs += len(good)
        # Verify the converse to the cut test. With t deletions, the
        # entry-to-exit reachability relation contains a full (k-t)-square.
        # Squares in successive exterior blocks compose under ANY matching:
        # their middle port sets intersect since total damage is < k.
        for S in damage:
            R = closure(A, full ^ S)
            z = k - S.bit_count()
            for j, I in good:
                rectangle_checks += 1
                for group in groups[I, z]:
                    common = E
                    for i in group:
                        common &= R[i]
                    if common.bit_count() >= z:
                        break
                else:
                    raise AssertionError(("missing transit rectangle", k, A, I, S))

        scores = Counter()
        for j, I in good:
            critical = critical_all
            for edge, selector in conditional:
                if selector >> j & 1:
                    critical |= edge
            scores[arcs.bit_count() - critical.bit_count()] += factorial(k)
        low = min(scores)
        for L in (2, 3):
            strong[L] += sum(scores.values()) ** L
            if L*low < best[L]:
                best[L], ties[L] = L*low, 0
            if L*low == best[L]:
                ties[L] += scores[low] ** L
    print("cut enumeration k", k, "matrices", matrices, "strong local pairs", local_pairs,
          "verified transit rectangles", rectangle_checks)
    for L in (2, 3):
        print("L, degree-admissible, strong, minimum, minimizers:",
              L, degree[L], strong[L], best[L], ties[L], flush=True)

def direct(k, L, A, injection):
    m = len(A)
    n = m*L
    rows = [a << (b*m) for b in range(L) for a in A]
    for b in range(L):
        for x, y in enumerate(injection):
            rows[b*m+x] |= 1 << (((b+1) % L)*m+y)
    lives = [((1 << n)-1) ^ sum(1 << i for i in S)
             for t in range(k) for S in combinations(range(n), t)]
    def failures(B):
        return sum(any(r != live for i, r in enumerate(closure(B, live)) if live >> i & 1)
                   for live in lives)
    assert failures(rows) == 0
    dispensable = []
    witness_counts = Counter()
    for x, row in enumerate(rows):
        for y in range(n):
            if row >> y & 1:
                B = rows.copy()
                B[x] ^= 1 << y
                count = failures(B)
                witness_counts[count] += 1
                if not count:
                    dispensable.append((x, y))
    first = [(x, y) for x, y in dispensable if x < m]
    assert all(y < m for x, y in first)
    assert set(dispensable) == {(b*m+x, b*m+y) for b in range(L) for x, y in first}
    deg = [(sum(row >> i & 1 for row in rows), rows[i].bit_count()) for i in range(m)]
    print("full graph k,L", (k,L), "rows", A, "injection", injection,
          "(in,out)", deg, "vertex-deletion sets", len(lives),
          "dispensable per block", first,
          "histogram (#separating deletion sets, #arcs)", sorted(witness_counts.items()),
          flush=True)

for k, A, injection in [(2, (6,9,9,6), (2,3)), (3, (6,9,25,23,15), (1,4,0))]:
    search_by_cuts(k)
    for L in (2,3):
        direct(k, L, A, injection)
```
