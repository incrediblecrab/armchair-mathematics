```python
from itertools import combinations, permutations, product
from collections import Counter
from math import factorial, prod

def search(k):
    m = k + 2
    V = range(m)
    bit = [1 << i for i in V]
    full = (1 << m) - 1
    E = (1 << k) - 1
    ports = [sum(bit[i] for i in c) for c in combinations(V, k)]
    damage = [(s, full ^ sum(bit[i] for i in c))
              for s in range(k) for c in combinations(V, s)]
    rows = [[a for a in range(full + 1)
             if not a & bit[i] and a.bit_count() + (i < k) >= k] for i in V]

    def closure(A, live):
        R = [(A[i] | bit[i]) & live if bit[i] & live else 0 for i in V]
        for j in V:
            for i in V:
                if R[i] & bit[j]:
                    R[i] |= R[j]
        return R

    relabel = []
    for p0 in permutations(range(k)):
        for p1 in permutations(range(k, m)):
            p = p0 + p1
            lut = [sum(bit[p[i]] for i in V if a & bit[i]) for a in range(full + 1)]
            inv = [p.index(i) for i in V]
            relabel.append((lut, inv))

    seen = set()
    degree_rings, strong_rings = Counter(), Counter()
    local_hist, ring_hist = Counter(), {2: Counter(), 3: Counter()}
    representatives = 0
    best, example = m*m + 1, None
    for A in product(*rows):
        if A in seen:
            continue
        orbit = {tuple(lut[A[i]] for i in inv) for lut, inv in relabel}
        seen.update(orbit)
        w = len(orbit)
        representatives += 1
        outd = [A[i].bit_count() + (i < k) for i in V]
        ind = [sum(bool(a & bit[i]) for a in A) for i in V]
        Is = [I for I in ports if all(
            ind[i] + bool(I & bit[i]) >= k + (outd[i] == k) for i in V)]
        for L in (2, 3):
            degree_rings[L] += w * (factorial(k) * len(Is))**L
        if not Is:
            continue

        for s, live in damage:
            R = closure(A, live)
            survivor = [i for i in V if live & bit[i]]
            if s < k-1:
                # These verified ports allow all distributed deletions to be
                # composed, independently of the injections on the boundaries.
                good_in = sum(bit[i] for i in survivor if R[i] == live)
                good_out = E
                for i in survivor:
                    good_out &= R[i]
                assert good_out.bit_count() >= k-s, (k, A, live, "out")
                assert all((I & good_in).bit_count() >= k-s for I in Is), (k, A, live, Is)
            if any(not (R[i] & E) for i in survivor):
                Is = []
                break
            ancestors = [sum(bit[j] for j in survivor if R[j] & bit[i]) for i in survivor]
            Is = [I for I in Is if all(I & anc for anc in ancestors)]
            if not Is:
                break
        if not Is:
            continue

        disp = {I: [] for I in Is}
        for x in V:
            if outd[x] == k:
                continue
            for y in V:
                if not A[x] & bit[y]:
                    continue
                poss = [I for I in Is if ind[y] + bool(I & bit[y]) > k]
                if not poss:
                    continue
                B = list(A)
                B[x] ^= bit[y]
                for s, live in damage:
                    if not (live & bit[x] and live & bit[y]):
                        continue
                    R = closure(B, live)
                    if R[x] & bit[y]:
                        continue
                    # The remaining budget can kill all reachable exits, or
                    # all entries reaching y, at their opposite boundary ends.
                    budget = k-1-s
                    if (R[x] & E).bit_count() <= budget:
                        poss = []
                        break
                    anc = sum(bit[i] for i in V if R[i] & bit[y])
                    poss = [I for I in poss if (I & anc).bit_count() > budget]
                    if not poss:
                        break
                for I in poss:
                    disp[I].append((x, y))

        local = Counter()
        for I, edges in disp.items():
            n = len(edges)
            local[n] += factorial(k)
            local_hist[n] += w
            if n < best:
                best = n
                example = dict(rows=A, exits=tuple(range(k)),
                               entries=tuple(i for i in V if I & bit[i]),
                               dispensable=edges)
        power = Counter({0: 1})
        for L in (1, 2, 3):
            nxt = Counter()
            for a, c in power.items():
                for b, d in local.items():
                    nxt[a+b] += c*d
            power = nxt
            if L >= 2:
                strong_rings[L] += w * (factorial(k) * len(Is))**L
                for n, c in power.items():
                    ring_hist[L][n] += w*c

    assert len(seen) == prod(map(len, rows))
    print("k", k, "row-admissible matrices", len(seen), "symmetry representatives", representatives)
    print("local histogram (matrix, entry set; fixed labelled exits)", sorted(local_hist.items()))
    for L in (2, 3):
        h = ring_hist[L]
        assert sum(h.values()) == strong_rings[L]
        n = min(h)
        print("blocks", L, "degree-admissible", degree_rings[L], "strong", strong_rings[L],
              "minimum dispensable", n, "attaining minimum", h[n])
    print("minimum example; row masks use bit j for head j:", example, flush=True)

for k in (2, 3):
    search(k)
```
