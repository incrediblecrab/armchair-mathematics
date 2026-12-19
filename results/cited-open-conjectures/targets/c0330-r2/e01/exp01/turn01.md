```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb

def edge(i, j):
    if i > j:
        i, j = j, i
    return 1 << (j * (j - 1) // 2 + i)

def bits(mask):
    while mask:
        e = mask & -mask
        yield e
        mask ^= e

def path_comparator(k):
    q = k + 1
    full = (1 << comb(q, 2)) - 1
    has_path = bytearray(full + 1)
    for p in permutations(range(q), k):
        has_path[sum(edge(i, j) for i, j in zip(p, p[1:]))] = 1
    for g in range(full + 1):
        if has_path[g]:
            for e in bits(full ^ g):
                has_path[g | e] = 1
    sat = [g for g in range(full + 1) if not has_path[g]
           and all(has_path[g | e] for e in bits(full ^ g))]
    best = min(sat, key=int.bit_count)
    return best.bit_count(), full ^ best, Counter(g.bit_count() for g in sat)

def search(k):
    N = 2 * k + 3
    pairs = list(combinations(range(N), 2))
    ends = {edge(i, j): (i, j) for i, j in pairs}
    star = [sum(edge(v, w) for w in range(N) if w != v) for v in range(N)]
    B = [(i, j) for i, j in combinations(range(k), 2) if j - i > 1]
    b = len(B)
    sat, control, hist = path_comparator(k)
    threshold = comb(k + 1, 2) - sat + 1
    print(f"k={k}, N={N}, sat({k+1},P_{k})={sat}, "
          f"labelled path-saturated counts by size={dict(sorted(hist.items()))}")

    # All labelled ordinary subgraphs of complement(P_k), with a path ordering.
    allowed = {}
    for p in permutations(range(k)):
        A = sum(edge(p[i], p[j]) for i, j in B)
        S = A
        while True:
            allowed[S] = p
            if not S:
                break
            S = (S - 1) & A

    @cache
    def embedding(R):
        E = [ends[e] for e in bits(R)]
        V = sorted({i for ij in E for i in ij})
        if len(V) > k:
            return None
        rank = {v: i for i, v in enumerate(V)}
        p = allowed.get(sum(edge(rank[i], rank[j]) for i, j in E))
        if p is None:
            return None
        return tuple(V[i] if i < len(V) else -1 for i in p)

    def works(F, z):
        R = F & ~star[z]
        return R.bit_count() <= b and embedding(R) is not None

    def witness(F):
        return next((z for z in range(N) if works(F, z)), -1)

    def certificate(F, e):
        z = witness(F ^ e)
        assert z >= 0 and z not in ends[e]
        p = embedding((F ^ e) & ~star[z])
        filler = iter(v for v in range(N) if v != z and v not in p)
        path = tuple(next(filler) if v == -1 else v for v in p)
        centers = sorted(set(range(N)) - {z} - set(path))
        required = (list(combinations(centers, 2))
                    + [(c, v) for c in centers for v in path]
                    + list(zip(path, path[1:])))
        assert all(not ((F ^ e) & edge(i, j)) for i, j in required)
        return ends[e], z, path, centers

    # Check the copy predicate on a known sharp host, including every nonedge.
    assert witness(control) == -1
    for e in bits(control):
        certificate(control, e)
    print("Sharp control verified; complement edges:", control.bit_count())

    # Fix one restored edge ab and its omitted vertex z. Other than ab and
    # z's star, all complement edges must lie in the fixed template B.
    # N is enough for k path vertices, two new endpoints, z, and k new leaves.
    # Unused vertices are isolates. Further isolates cannot change the test:
    # if omitting an isolate works, omitting any vertex works.
    for m in range(threshold, b + k + 2):
        candidates = set()
        for r in range(b + 1):
            d = m - 1 - r
            if not 0 <= d <= k:
                continue
            for subset in combinations(B, r):
                base = sum(edge(i, j) for i, j in subset)
                for q in range(k, k + 3):
                    for a, c in combinations(range(q), 2):
                        if any(v not in (a, c) for v in range(k, q)):
                            continue
                        ab = edge(a, c)
                        if base & ab:
                            continue
                        z = q
                        for fresh in range(d + 1):
                            leaves = sum(edge(z, z + 1 + j) for j in range(fresh))
                            for nbrs in combinations(range(q), d - fresh):
                                F = base | ab | leaves | sum(edge(z, j) for j in nbrs)
                                if all((F & st).bit_count() <= k for st in star):
                                    candidates.add(F)

        counts = {}
        first_hit = None
        for F in sorted(candidates):
            h = sum(bool(F & st) for st in star)
            row = counts.setdefault(h, [0, 0, -1, 0])
            row[0] += 1
            if witness(F) != -1:
                continue
            row[1] += 1
            repaired = sum(witness(F ^ e) != -1 for e in bits(F))
            row[2] = max(row[2], repaired)
            if repaired == m:
                row[3] += 1
                if first_hit is None:
                    first_hit = F
        print(f"m={m}: support -> (distinct generated masks, copy-free hosts, "
              f"max repaired of {m} among copy-free, saturated hits)")
        print({h: tuple(row) for h, row in sorted(counts.items())})
        if first_hit is not None:
            F = first_hit
            print("COUNTEREXAMPLE:", dict(k=k, s=N-k-1, n=N,
                  complement_edges=[ends[e] for e in bits(F)],
                  host_size=comb(N, 2)-m, conjectured_size=comb(N, 2)-threshold+1))
            print("Base embedding possible by omitted vertex:", [works(F, z) for z in range(N)])
            for e in bits(F):
                print("restored edge, omitted vertex, ordered path, centers:", certificate(F, e))

for k in (4, 5):
    search(k)
```
