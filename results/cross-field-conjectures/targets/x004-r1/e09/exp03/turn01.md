```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import lcm
from random import Random

M = 12
ID = tuple(range(M))
ALL = (1 << M) - 1
SEED = 315
rng = Random(SEED)
stats = {L: Counter() for L in (8, 10, 12)}
depths = {L: Counter() for L in stats}
orbit_depths = {L: Counter() for L in stats}
entries_by_depth = Counter()
prefixes_by_depth = Counter()
witnesses = 0

def swap(s, i, j):
    r = s[i]
    r = r[:j] + (r[j+1], r[j]) + r[j+2:]
    return (s[0], r) if i else (r, s[1])

@lru_cache(maxsize=65536)
def rr(s):
    left, first = ALL, 0
    ptr = [0, 0]
    for turn in range(M):
        i = turn % 2
        while not (left & (1 << s[i][ptr[i]])):
            ptr[i] += 1
        bit = 1 << s[i][ptr[i]]
        left ^= bit
        if i == 0:
            first |= bit
    return first

def bundle(s, i):
    return rr(s) ^ (ALL if i else 0)

def top_masks(r):
    mask, out = 0, []
    for x in r[:-1]:
        mask |= 1 << x
        out.append(mask)
    return tuple(out)

def exact_gaps(constraints):
    # Maximize t subject to a.w >= b*t, w >= 0, 0 <= t <= 1.
    # Zero is a feasible initial point. Homogeneity makes the optimum 0 or 1.
    k = M - 1
    cs = dict(constraints)
    for j in range(k):
        a = tuple(int(j == h) for h in range(k))
        cs[a] = 1
    rows = [([-x for x in a] + [b], 0) for a, b in cs.items()]
    rows.append(([0]*k + [1], 1))
    n = len(rows)
    basis = [k + 1 + j for j in range(n)]
    tab = [[Fraction(x) for x in a + [int(i == j) for j in range(n)] + [rhs]]
           for i, (a, rhs) in enumerate(rows)]
    tab.append(list(map(Fraction, [0]*k + [-1] + [0]*(n+1))))
    while True:
        col = next((j for j, x in enumerate(tab[-1][:-1]) if x < 0), None)
        if col is None:
            break
        eligible = [i for i in range(n) if tab[i][col] > 0]
        assert eligible, "bounded objective unexpectedly unbounded"
        row = min(eligible, key=lambda i: (tab[i][-1]/tab[i][col], basis[i]))
        p = tab[row][col]
        tab[row] = [x/p for x in tab[row]]
        for i in range(n+1):
            if i != row and (f := tab[i][col]):
                tab[i] = [x-f*y for x, y in zip(tab[i], tab[row])]
        basis[row] = col
    assert tab[-1][-1] in (0, 1)
    if tab[-1][-1] == 0:
        return None
    w = [Fraction(0)]*k
    for i, j in enumerate(basis):
        if j < k:
            w[j] = tab[i][-1]
    assert all(sum(x*y for x, y in zip(a, w)) >= b for a, b in cs.items())
    return w

def experiment(truth):
    global witnesses
    tops = tuple(map(top_masks, truth))

    @lru_cache(None)
    def counts(i, mask):
        return tuple((mask & t).bit_count() for t in tops[i])

    def diff(i, new, old):
        return tuple(x-y for x, y in zip(counts(i, new), counts(i, old)))

    entries = defaultdict(list)

    def prefix(s, path):
        entries[s].append(path)
        prefixes_by_depth[len(path)] += 1
        if len(path) == 2:
            return
        for i in range(2):
            old = bundle(s, i)
            for j in range(M-1):
                q = swap(s, i, j)
                if max(diff(i, bundle(q, i), old)) > 0:
                    prefix(q, path + ((i, j),))

    prefix(truth, ())
    for paths in entries.values():
        entries_by_depth[min(map(len, paths))] += 1

    def assess(entry, target, target2, pre, lap, st):
        global witnesses
        s = truth
        cs = [{}, {}]
        trace = []
        for t, (i, j) in enumerate(pre + lap*3):
            if t == len(pre):
                assert s == entry
            if t == len(pre) + len(lap):
                assert s == target
            if t == len(pre) + 2*len(lap):
                assert s == target2
            choices = [bundle(s, i)] + [bundle(swap(s, i, h), i) for h in range(M-1)]
            chosen = choices[j+1]
            for h, alt in enumerate(choices):
                a = diff(i, chosen, alt)
                cs[i][a] = max(cs[i].get(a, 0), int(h == 0))
            trace.append((i, j, choices))
            s = swap(s, i, j)
        assert s == entry
        st["prefix_loop_LPs"] += 1
        gaps = [exact_gaps(c) for c in cs]
        if None in gaps:
            st["infeasible"] += 1
            return
        values = []
        for r, w in zip(truth, gaps):
            scale = lcm(*(x.denominator for x in w))
            u = [0]*M
            for h in reversed(range(M-1)):
                u[r[h]] = u[r[h+1]] + int(w[h]*scale)
            values.append(u)
        replay = []
        for i, j, choices in trace:
            pay = [sum(values[i][x] for x in ID if (b >> x) & 1) for b in choices]
            assert pay[j+1] == max(pay) and pay[j+1] > pay[0]
            replay.append((i+1, j+1, pay))
        st["certified"] += 1
        witnesses += 1
        if witnesses == 1:
            print("WITNESS: items 0..11; agents and cuts one-based")
            print("truth", truth, "utilities in item order", values)
            print("entry", entry, "prefix length", len(pre), "lap length", len(lap))
            print("replay (agent,cut,[stay,cut1,...,cut11])", replay, flush=True)

    for entry, prelist in entries.items():
        pos = [{x: h for h, x in enumerate(r)} for r in entry]
        for triple in combinations(ID, 3):
            spans = [max(p[x] for x in triple)-min(p[x] for x in triple) for p in pos]
            if any(d not in (3, 4) for d in spans):
                continue
            a, b, c = triple
            T = (1 << a) | (1 << b) | (1 << c)
            for cycle in ((a, b, c), (a, c, b)):
                perm = list(ID)
                for x, y in zip(cycle, cycle[1:] + cycle[:1]):
                    perm[x] = y

                def relabel(s):
                    return tuple(tuple(perm[x] for x in r) for r in s)

                rotbits = {
                    sum(1 << x for x in subset): sum(1 << perm[x] for x in subset)
                    for size in range(4) for subset in combinations(triple, size)
                }

                def rotate_mask(z):
                    return (z & ~T) | rotbits[z & T]

                target = relabel(entry)
                target2 = relabel(target)
                assert relabel(target2) == entry
                rank = [{x: h for h, x in enumerate(r)} for r in target]
                L = sum(rank[i][x] > rank[i][y] for i in range(2)
                        for x, y in combinations(entry[i], 2))
                assert L == 2*(sum(spans)-2)
                st = stats[L]
                st["oriented_targets"] += 1

                def walk(s, path, orbit_ok):
                    d = len(path)
                    depths[L][d] += 1
                    if orbit_ok:
                        orbit_depths[L][d] += 1
                    if s == target:
                        assert d == L
                        st["complete_three_top_tests"] += 1
                        st["complete_orbit_sum"] += int(orbit_ok)
                        # Even orbit-sum failures are sent to the exact LP.
                        for pre in prelist:
                            assess(entry, target, target2, pre, path, st)
                        return
                    advanced = False
                    for i, r in enumerate(s):
                        old = bundle(s, i)
                        for j in range(M-1):
                            if rank[i][r[j]] < rank[i][r[j+1]]:
                                continue
                            st["geodesic_edges_examined"] += 1
                            q = swap(s, i, j)
                            new = bundle(q, i)
                            if not ((old ^ new) & ~T):
                                continue
                            st["outside_change"] += 1
                            u, v = new, old
                            ds = []
                            for lap_no in range(3):
                                delta = diff(i, u, v)
                                if max(delta) <= 0:
                                    break
                                ds.append(delta)
                                st[f"pass_first_{lap_no+1}_top_tests"] += 1
                                u, v = rotate_mask(u), rotate_mask(v)
                            if len(ds) != 3:
                                continue
                            assert (u, v) == (new, old)
                            sum_ok = any(sum(col) > 0 for col in zip(*ds))
                            advanced = True
                            walk(q, path + ((i, j),), orbit_ok and sum_ok)
                    if d == 0 and advanced:
                        st["targets_with_first_move"] += 1

                walk(entry, (), True)
    counts.cache_clear()

seen = set()
while len(seen) < 128:
    r = tuple(rng.sample(ID, M))
    if r not in seen:
        seen.add(r)
        experiment((ID, r))

print("seed", SEED, "distinct truths", len(seen))
print("prefix histories by length", sorted(prefixes_by_depth.items()))
print("distinct (truth,entry) by minimum prefix length", sorted(entries_by_depth.items()))
for L, st in stats.items():
    print("period", 3*L, dict(sorted(st.items())))
    print("  path counts by first-lap depth, three top tests:", sorted(depths[L].items()))
    print("  also passing orbit-sum on every edge:", sorted(orbit_depths[L].items()))
print("certified counterexamples", witnesses)
```
