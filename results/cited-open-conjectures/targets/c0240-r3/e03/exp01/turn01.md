```python
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
import networkx as nx

def points(mask, p):
    return [i for i in range(p) if mask >> i & 1]

def search(p):
    full = (1 << p) - 1

    def rot(x, t):
        return ((x << t) & full) | (x >> (p - t))

    canonical = {}
    def hole_rep(h):
        if h not in canonical:
            orbit = [rot(h, t) for t in range(p)]
            least = min(orbit)
            canonical.update(dict.fromkeys(orbit, least))
        return canonical[h]

    for d in (7, 8, 9):
        seen = set()
        hist = Counter()
        best_r = -1
        max_eligible = 0

        for D in range(full + 1):
            if D.bit_count() != d or D in seen:
                continue
            dp = points(D, p)
            for a in range(1, p):
                aD = sum(1 << (a * i % p) for i in dp)
                seen.update(rot(aD, t) for t in range(p))

            reps = set()
            h = D
            while h:
                reps.add(hole_rep(h))
                h = (h - 1) & D

            translates = [rot(D, t) for t in range(p)]
            graph = nx.Graph()
            covers = {}
            for h in sorted(reps):
                c = sum(1 << t for t, Dt in enumerate(translates) if h & Dt == h)
                shifted = [rot(c, t) for t in range(p)]
                if not all(c & ct for ct in shifted):
                    continue
                graph.add_node(h)
                for k, ck in covers.items():
                    if all(ck & ct for ct in shifted):
                        graph.add_edge(h, k)
                covers[h] = c

            clique = max(nx.find_cliques(graph), key=len, default=[])
            r = len(clique)
            hist[r] += 1
            max_eligible = max(max_eligible, len(graph))
            if r > best_r:
                best_r, best_D, best_H = r, D, sorted(clique)

        assert len(seen) == comb(p, d)
        # Independently replay the largest witness using the paper's intersection test.
        B = set(range(p)) - set(points(best_D, p))
        Bt = [{(i + t) % p for i in B} for t in range(p)]
        holes = {frozenset()}
        for h in best_H:
            for t in range(p):
                holes.add(frozenset((i + t) % p for i in points(h, p)))
        family = [set(range(p)) - h for h in holes]
        assert len(family) == 1 + p * best_r
        min_translates = min(
            sum(T <= common for T in Bt)
            for S, U in combinations_with_replacement(family, 2)
            for common in [S & U]
        )
        assert min_translates >= 1
        print(f"p={p} d={d} labelled_D={len(seen)} affine_classes={sum(hist.values())}",
              f"histogram(r:classes)={dict(sorted(hist.items()))}",
              f"max_self_compatible_orbits={max_eligible}",
              f"strict_target_r={((1 << d) - 1) // p + 1}", flush=True)
        print(f"  max_family={len(family)} benchmark={1 << d}",
              f"D={points(best_D, p)} H={[points(h, p) for h in best_H]}",
              f"verified_unordered_pairs_including_self={comb(len(family)+1, 2)}",
              f"min_translates_in_intersection={min_translates}", flush=True)

for p in (17, 19):
    search(p)
```
