```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb, prod
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

parents = [(3, 6, 6), (4, 5, 6), (5, 5, 5)]

def grid(a):
    return list(product(*(range(v + 1) for v in a)))

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def maskof(indices):
    return sum(1 << int(i) for i in indices)

def delta(m, s):
    return comb(m, s) - (comb(m, s - 1) if s else 0)

grids = set()
for m in parents:
    totals = Counter()
    weighted_rank = 0
    for s in grid(tuple(v // 2 for v in m)):
        a = tuple(sorted(v - 2*j for v, j in zip(m, s)))
        D = 6 - sum(s)
        assert sum(a) == 2*D + 3
        if D < 0:
            totals["negative D"] += 1
            continue
        levels = Counter(map(sum, grid(a)))
        r, w = levels[D], max(levels.values())
        assert w - r == max(0, min(2, D + 3 - max(a)))
        totals[f"gap {w-r}"] += 1
        weighted_rank += prod(delta(v, j) for v, j in zip(m, s)) * r
        if w > r:
            grids.add(a)
    assert weighted_rank == comb(15, 6)
    print("parent", m, "boxes", dict(totals), "weighted rank", weighted_rank)
print("distinct positive-gap grids", len(grids), flush=True)

def search(a, seconds):
    end = monotonic() + seconds
    F = grid(a)
    A = np.array(F)
    n = len(F)
    D = (sum(a) - 3) // 2
    r = sum(sum(f) == D for f in F)
    k = r + 1
    full = (1 << n) - 1
    lt = np.all(A[:, None, :] <= A[None, :, :], axis=2)
    np.fill_diagonal(lt, False)
    inc = [maskof(np.flatnonzero(~(lt[i] | lt[:, i]))) ^ (1 << i)
           for i in range(n)]
    calls = nodes = 0

    @lru_cache(maxsize=120000)
    def width(B):
        nonlocal calls
        calls += 1
        if monotonic() >= end:
            raise TimeoutError
        ids = list(bits(B))
        if not ids:
            return 0
        edges = csr_matrix(lt[np.ix_(ids, ids)])
        matching = maximum_bipartite_matching(edges, perm_type="column")
        return len(ids) - int(np.count_nonzero(matching >= 0))

    probes = []
    for p in F:
        if sum(p) != D + 1:
            continue
        boxes = []
        room = np.subtract(a, p)
        for t in grid(p):
            lo = np.array(t)
            realizes = np.all((lo <= A) & (A <= lo + room), axis=1)
            boxes.append((t, maskof(np.flatnonzero(realizes))))
        probes.append((p, boxes))

    closed = set()

    def visit(B):
        nonlocal nodes
        if monotonic() >= end:
            raise TimeoutError
        if B in closed or width(B) < k:
            return None
        nodes += 1
        rows = []
        for p, boxes in probes:
            cuts = {B & box for _, box in boxes}
            if 0 in cuts:
                continue  # This probe already has a missing trace.
            minimal = []
            for cut in sorted(cuts, key=lambda x: (x.bit_count(), x)):
                if not any((old & cut) == old for old in minimal):
                    minimal.append(cut)
            rows.append(minimal)
        if not rows:
            # Thin to an inclusion-minimal subposet of width at least k.
            for i in list(bits(B)):
                if width(B ^ (1 << i)) >= k:
                    B ^= 1 << i
            assert B.bit_count() == k
            assert all((inc[i] & B).bit_count() == k - 1 for i in bits(B))
            cert = [(p, next(t for t, box in boxes if not B & box))
                    for p, boxes in probes]
            return [F[i] for i in bits(B)], cert

        best = None
        for row in sorted(rows, key=lambda row: (len(row), -row[0].bit_count())):
            live = []
            for cut in row:
                child = B ^ cut
                if child not in closed and width(child) >= k:
                    live.append(child)
                    if best is not None and len(live) >= len(best):
                        break
            if not live:
                closed.add(B)
                return None
            if best is None or len(live) < len(best):
                best = live
        for child in best:
            hit = visit(child)
            if hit is not None:
                return hit
        closed.add(B)
        return None

    w = width(full)
    assert w == sum(sum(f) == D + 1 for f in F)
    try:
        # A single orbit shatters a (D+1)-probe iff this sum is at least D+1.
        B = maskof(i for i, f in enumerate(F)
                   if sum(min(x, v-x) for x, v in zip(f, a)) <= D)
        B = maskof(i for i in bits(B) if 1 + width(B & inc[i]) >= k)
        hit = visit(B)
        status = "CLOSED" if hit is None else "RESIDUAL WITNESS"
    except TimeoutError:
        status, hit = "TIMEOUT", None
    width.cache_clear()
    return status, (D, r, w, len(probes), nodes, calls), hit

start = monotonic()
counts = Counter()
for a in sorted(grids, key=lambda a: (sum(a), a)):
    remaining = 265 - (monotonic() - start)
    if remaining < 1:
        print("not run", a)
        counts["NOT RUN"] += 1
        continue
    status, stats, hit = search(a, min(15, remaining))
    counts[status] += 1
    print(a, status, "(D,rank,width,probes,nodes,matching calls)", stats, flush=True)
    if hit is not None:
        print("profiles:", hit[0], "missing (probe,trace):", hit[1], flush=True)
print("TOTAL", dict(counts))
```
