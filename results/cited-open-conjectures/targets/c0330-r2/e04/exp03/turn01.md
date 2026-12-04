```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from math import comb

V = range(14)
T = range(4, 14)
bits = [1 << x for x in V]
tree = {(4, 5+i) for i in range(3)} | {
    (5+i, 8+2*i+j) for i in range(3) for j in range(2)
}
tree_nonedges = set(combinations(T, 2)) - tree
deletions = list(combinations_with_replacement(T, 4))
assert len(tree) == 9 and len(deletions) == 715

autos = []
for p in permutations(range(3)):
    for flip in product(range(2), repeat=3):
        f = list(V)
        for i in range(3):
            f[5+i] = 5+p[i]
            for j in range(2):
                f[8+2*i+j] = 8+2*p[i]+(j ^ flip[i])
        autos.append(f)

def image(edges, f):
    return tuple(sorted((min(f[a], f[b]), max(f[a], f[b])) for a, b in edges))

def toggle(g, a, b):
    g[a] ^= bits[b]
    g[b] ^= bits[a]

def graph(chords, deleted):
    g = [0]*14
    for a, b in combinations(V, 2):
        if a < 4 or (a, b) in tree or (a, b) in chords:
            toggle(g, a, b)
    for a, b in enumerate(deleted):
        toggle(g, a, b)
    return g

@lru_cache(None)
def quads(eligible):
    return [(a, b, c, d, bits[b]|bits[c]|bits[d], bits[c]|bits[d], bits[d])
            for a, b, c, d in combinations((x for x in V if eligible & bits[x]), 4)]

def path6(g, mask):
    def extend(v, remaining, need):
        if need == 0:
            return (v,)
        choices = g[v] & remaining
        while choices:
            bit = choices & -choices
            choices ^= bit
            suffix = extend(bit.bit_length()-1, remaining ^ bit, need-1)
            if suffix is not None:
                return (v,) + suffix
        return None
    starts = mask
    while starts:
        bit = starts & -starts
        starts ^= bit
        ans = extend(bit.bit_length()-1, mask ^ bit, 5)
        if ans is not None:
            return ans
    return None

def witness(g, cache, tree_add=0):
    eligible = sum(bits[v] for v in V if g[v].bit_count() >= 9)
    for a, b, c, d, bcd, cd, dbit in quads(eligible):
        if g[a] & bcd != bcd or g[b] & cd != cd or not g[c] & dbit:
            continue
        common = g[a] & g[b] & g[c] & g[d]
        if common.bit_count() < 6:
            continue
        if common & 15:
            path = path6(g, common)
        else:
            # For fixed chords and added tree edge, this induced graph
            # is independent of every center-to-tree deletion.
            key = tree_add, common
            if key not in cache:
                cache[key] = path6(g, common)
            path = cache[key]
        if path is not None:
            return (a, b, c, d), path
    return None

def after(g, a, b, cache):
    assert not g[a] & bits[b]
    toggle(g, a, b)
    ans = witness(g, cache, 14*a+b if a >= 4 else 0)
    toggle(g, a, b)
    return ans

seed = graph((), ())
assert witness(seed, {}) is None
assert all(after(seed, a, b, {}) is not None for a, b in tree_nonedges)
print("Benchmark:", comb(4, 2)+4*10+(10-10//10), "seed repairs:", len(tree_nonedges), flush=True)

for pair in [(4, 5), (5, 6)]:
    group = [f for f in autos if {f[x] for x in pair} == set(pair)]
    allowed = sorted(e for e in tree_nonedges if set(pair).intersection(e))
    chordsets = list(combinations(allowed, 3))
    seen_chords = set()
    tested = nfree = nreps = nchordreps = 0
    center_hist, total_hist, finalist_hist = Counter(), Counter(), Counter()
    best = best_finalist = None
    for chords in chordsets:
        if chords in seen_chords:
            continue
        orbit = {image(chords, f) for f in group}
        seen_chords.update(orbit)
        stab = [f for f in group if image(chords, f) == chords]
        nchordreps += 1
        seen_del = set()
        cache = {}
        remaining = sorted(tree_nonedges - set(chords))
        assert len(remaining) == 33
        for deleted in deletions:
            if deleted in seen_del:
                continue
            dorbit = {tuple(sorted(f[x] for x in deleted)) for f in stab}
            seen_del.update(dorbit)
            weight = len(orbit)*len(dorbit)
            tested += weight
            nreps += 1
            g = graph(chords, deleted)
            assert sum(m.bit_count() for m in g) == 108
            if witness(g, cache) is not None:
                continue
            nfree += weight
            failed_center = [(a,b) for a,b in enumerate(deleted) if after(g,a,b,cache) is None]
            nc = 4-len(failed_center)
            center_hist[nc] += weight
            failed = failed_center + [(a,b) for a,b in remaining if after(g,a,b,cache) is None]
            score = 37-len(failed)
            total_hist[score] += weight
            item = (score, chords, deleted, failed)
            if best is None or score > best[0]:
                best = item
            if nc == 4:
                finalist_hist[score] += weight
                if best_finalist is None or score > best_finalist[0]:
                    best_finalist = item
            if not failed:
                print("COUNTEREXAMPLE:", item, flush=True)
                negative = []
                for q in combinations(V, 4):
                    if all(g[a] & bits[b] for a,b in combinations(q, 2)):
                        a,b,c,d = q
                        mask = g[a] & g[b] & g[c] & g[d]
                        assert path6(g, mask) is None
                        negative.append((q,mask))
                print("Original four-cliques and common-neighbor bitmasks:", negative)
                print("Addition witnesses:", [(e,after(g,*e,{})) for e in
                                               list(enumerate(deleted))+remaining], flush=True)
                raise SystemExit
        assert len(seen_del) == 715
    assert tested == len(chordsets)*715 and len(seen_chords) == len(chordsets)
    print("PAIR", pair, "chord choices", len(chordsets), "chord orbits", nchordreps,
          "joint orbits", nreps, "assignments", tested, "free", nfree, flush=True)
    print("Center repairs histogram:", sorted(center_hist.items()))
    print("All repairs histogram:", sorted(total_hist.items()))
    print("All repairs histogram conditional on 4 center repairs:", sorted(finalist_hist.items()))
    print("Best (score,chords,deleted endpoints,failed edges):", best)
    print("Best conditional on 4 center repairs:", best_finalist, flush=True)
```
