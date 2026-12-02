```python
from itertools import combinations, product
from collections import Counter

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def search(a, b, uncovered, reps):
    n = a*b
    full = (1 << n) - 1
    def vertex(i, j):
        return (i % a)*b + j % b
    edges = sorted({tuple(sorted((vertex(i, j), v)))
                    for i, j in product(range(a), range(b))
                    for v in (vertex(i+1, j), vertex(i, j+1))})
    alive_sets = [full ^ sum(1 << v for v in S)
                  for r in (0, 1, 2) for S in combinations(range(n), r)]
    total_hist = Counter()
    tested = 0
    for m, weight in reps:
        M = [edges[j] for j in bits(m)]
        assert len({v for e in M for v in e}) == 2*len(M) == n-uncovered
        q = 1 << len(M)
        all_signs = (1 << q) - 1
        tested += weight*q
        base = [0]*n
        present = {}
        singles = []
        for j, (u, v) in enumerate(M):
            # Bit j of signing t is 0 for u->v and 1 for v->u, where u<v.
            rev = sum(1 << t for t in range(q) if (t >> j) & 1)
            for x, y, signs in ((u, v, all_signs ^ rev), (v, u, rev)):
                present[x, y] = signs
                singles.append((1 << x, 1 << y, signs))
        for u, v in edges:
            if (u, v) not in present:
                base[u] |= 1 << v
                base[v] |= 1 << u
                present[u, v] = present[v, u] = all_signs

        def robust(drop=None):
            # Bit t of the result means signing t passes every deletion set.
            B = base.copy()
            optional = singles
            if drop is not None:
                u, v = drop
                if B[u] & (1 << v):
                    B[u] ^= 1 << v
                    B[v] ^= 1 << u
                    optional = singles + [(1 << v, 1 << u, all_signs)]
                else:
                    optional = [arc for arc in singles
                                if arc[:2] != (1 << u, 1 << v)]
            good = all_signs
            for alive in alive_sets:
                rest = alive
                comps = []
                while rest:
                    wave = comp = rest & -rest
                    while wave:
                        nbrs = 0
                        for u in bits(wave):
                            nbrs |= B[u]
                        wave = nbrs & rest & ~comp
                        comp |= wave
                    rest ^= comp
                    comps.append(comp)
                if len(comps) == 1:
                    continue
                # Every cut without a bidirected crossing is a union of
                # components. Test both directions of each unordered cut.
                unions = [0]
                for comp in comps[:-1]:
                    unions += [U | comp for U in unions]
                for U in unions[1:]:
                    W = alive ^ U
                    outgoing = incoming = 0
                    for x, y, signs in optional:
                        if x & U and y & W:
                            outgoing |= signs
                        elif x & W and y & U:
                            incoming |= signs
                    good &= outgoing & incoming
                    if not good:
                        return 0
            return good

        strong = robust()
        removable = {e: robust(e) for e in present} if strong else {}
        for e, val in removable.items():
            assert not (val & ~strong)
            assert not ((val ^ strong) & ~present[e])
        hist = Counter()
        best = None
        for t in bits(strong):
            sign = 1 << t
            out = [0]*n
            inc = [0]*n
            for (u, v), signs in present.items():
                if signs & sign:
                    out[u] |= 1 << v
                    inc[v] |= 1 << u
            assert all(min(x.bit_count(), y.bit_count()) >= 3 and
                       max(x.bit_count(), y.bit_count()) == 4 for x, y in zip(out, inc))
            heavy = [(u, v) for u in range(n) for v in bits(out[u])
                     if out[u].bit_count() > 3 and inc[v].bit_count() > 3]
            rem = {e for e in heavy if removable[e] & sign}
            assert rem == {e for e, val in removable.items() if val & present[e] & sign}
            hist[len(rem)] += 1
            if best is None or len(rem) < best[0]:
                best = (len(rem), t, heavy, rem, out, inc)

        print(f"rep={m:x} weight={weight} tested={q} strong={strong.bit_count()} "
              f"removable_hist={dict(sorted(hist.items()))}", flush=True)
        for k, count in hist.items():
            total_hist[k] += weight*count
        if best is not None:
            nr, t, heavy, rem, out, inc = best

            # Independent check of the attainer on actual directed adjacency.
            def reach(rows, start, alive):
                wave = seen = 1 << start
                while wave:
                    nxt = 0
                    for x in bits(wave):
                        nxt |= rows[x]
                    wave = nxt & alive & ~seen
                    seen |= wave
                return seen

            for alive in alive_sets:
                root = (alive & -alive).bit_length()-1
                assert reach(out, root, alive) == reach(inc, root, alive) == alive
            witnesses = {}
            direct_rem = set()
            for u in range(n):
                for v in bits(out[u]):
                    out[u] ^= 1 << v
                    for alive in alive_sets:
                        if alive & (1 << u) and alive & (1 << v):
                            if not reach(out, u, alive) & (1 << v):
                                witnesses[u, v] = tuple(bits(full ^ alive))
                                break
                    else:
                        direct_rem.add((u, v))
                    out[u] |= 1 << v
            assert direct_rem == rem
            print(f"  attainer sign={t:#x} heavy={len(heavy)} critical={len(heavy)-nr}"
                  f" removable={nr} deletion_sets={len(alive_sets)}", flush=True)
            if nr == 0:
                print("COUNTEREXAMPLE successor_masks=", out,
                      "heavy_arc_separators=", {e: witnesses[e] for e in heavy}, flush=True)
    print(f"HOST={a}x{b} uncovered={uncovered} tested_labelled={tested}"
          f" strong_labelled={sum(total_hist.values())} min_removable={min(total_hist, default=None)}"
          f" min_attainers={total_hist[min(total_hist)] if total_hist else 0}", flush=True)

for args in [
    (4, 4, 0, [(0xd4a48, 4)]), (4, 4, 2, [(0x54a48, 32)]),
    (3, 6, 0, [(0x582280412, 2)]),
    (3, 6, 2, [(0x182280412, 18), (0x282280412, 18)]),
    (4, 5, 0, [(0x1aa5248, 2)]), (4, 5, 2, [(0xaa5248, 20)])
]:
    search(*args)
```
