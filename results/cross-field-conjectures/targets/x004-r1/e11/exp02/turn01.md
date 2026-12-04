```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, lcm
from random import Random

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

@cache
def gaps(m, H):
    # Find d >= 1 with a.d >= b for every (a,b) in H.
    if all(sum(a) >= b for a, b in H):
        return (1,) * (m-1)
    # Exact feasibility dictionary: y=d-1 >= 0, slack=a.y+sum(a)-b >= 0.
    # Zero objective, dual simplex with Bland's rule.
    ordered = sorted(H)
    T = [[sum(a)-b, *a] for a, b in ordered]
    N = list(range(m-1))
    B = list(range(m-1, m-1+len(T)))
    while True:
        bad = [i for i, t in enumerate(T) if t[0] < 0]
        if not bad:
            d = [Fraction(1) for _ in N]
            for i, v in enumerate(B):
                if v < m-1:
                    d[v] += T[i][0]
            scale = lcm(*(x.denominator for x in d))
            w = tuple(int(scale*x) for x in d)
            g = gcd(*w)
            w = tuple(x//g for x in w)
            assert min(w) >= 1 and all(dot(a, w) >= b for a, b in H)
            return w
        i = min(bad, key=B.__getitem__)
        pos = [j for j in range(len(N)) if T[i][j+1] > 0]
        if not pos:
            return None
        j = min(pos, key=N.__getitem__)
        col = j+1
        inv = Fraction(1, T[i][col])
        t = [-x*inv for x in T[i]]
        t[col] = inv
        for k, s in enumerate(T):
            if k != i and s[col]:
                z = s[col]
                s[col] = 0
                T[k] = [x+z*y for x, y in zip(s, t)]
        T[i] = t
        B[i], N[j] = N[j], B[i]

@cache
def cuts(p):
    return tuple(p[:j] + (p[j+1], p[j]) + p[j+2:] for j in range(len(p)-1))

def audit(history, d, exponent):
    p0, q0 = history[0]
    m = len(p0)
    assert p0 == tuple(range(m))
    u = tuple(sum(d[j:]) for j in range(m))
    v = tuple((m-1-q0.index(j))**exponent for j in range(m))
    def score(p, q, i):
        left = set(p)
        out = 0
        for t in range(m):
            x = next(x for x in (p, q)[t%2] if x in left)
            left.remove(x)
            if t%2 == i:
                out += (u, v)[i][x]
        return out
    moves, menus = [], []
    for (p, q), (r, s) in zip(history, history[1:]):
        assert (r == p) != (s == q)
        i = int(r == p)
        before, after = ((p, r), (q, s))[i]
        j = next(j for j in range(m) if before[j] != after[j])
        assert after == before[:j]+(before[j+1], before[j])+before[j+2:]
        menu = []
        for k in range(-1, m-1):
            b = list(before)
            if k >= 0:
                b[k], b[k+1] = b[k+1], b[k]
            menu.append(score(p, b, i) if i else score(b, q, i))
        assert menu[j+1] == max(menu) and menu[j+1] > menu[0]
        moves.append((i+1, j+1))
        menus.append(menu)
    return dict(truth2=q0, u1_by_label=u, u2_by_label=v,
                moves_one_based=moves, menus_stay_then_cuts=menus)

def experiment(truth, exponent, C, hist, record):
    m = len(truth)
    ident = tuple(range(m))
    full = (1 << m)-1
    v = tuple((m-1-truth.index(j))**exponent for j in ident)
    truth_max = 0

    @cache
    def bundle(p, q):
        used = own = a = b = 0
        for t in range(m):
            if t % 2:
                while used & (1 << q[b]):
                    b += 1
                bit = 1 << q[b]
                b += 1
            else:
                while used & (1 << p[a]):
                    a += 1
                bit = 1 << p[a]
                a += 1
                own |= bit
            used |= bit
        return own

    @cache
    def score2(mask):
        return sum(v[j] for j in ident if mask & (1 << j))

    @cache
    def moves2(p, q):
        vals = [score2(full ^ bundle(p, s)) for s in cuts(q)]
        best = max(vals)
        if best <= score2(full ^ bundle(p, q)):
            return ()
        return tuple(s for s, w in zip(cuts(q), vals) if w == best)

    @cache
    def counts(mask):
        return tuple((mask & ((1 << h)-1)).bit_count() for h in range(1, m))

    @cache
    def menu1(p, q):
        return (bundle(p, q),) + tuple(bundle(r, q) for r in cuts(p))

    @cache
    def requirements(p, q, k):
        menu = menu1(p, q)
        new, stay = menu[k+1], menu[0]
        if new == stay:
            return None
        rows = set()
        for other in set(menu)-{new}:
            a = tuple(x-y for x, y in zip(counts(new), counts(other)))
            if max(a) <= 0:
                return None
            if min(a) < 0:
                rows.add((a, int(other == stay)))
            # Nonzero componentwise nonnegative rows follow from d >= 1.
        return frozenset(rows)

    def extend(H, p, q, k):
        R = requirements(p, q, k)
        if R is None:
            return None
        K = H | R
        return K if gaps(m, K) is not None else None

    def detect(h, x, H):
        if x in h:
            print("REPEATED LABELED PROFILE", "m", m, "exponent", exponent,
                  "time_indices", (h.index(x), len(h)),
                  audit(h+(x,), gaps(m, H), exponent), flush=True)
            raise SystemExit

    def two_rows(h0, H0, k):
        nonlocal truth_max
        p0, q0 = h0[-1]
        rows = (p0, cuts(p0)[k])
        seen_q = {q0}
        peak = 0
        capped = False
        def walk(row, q, h, H, sites):
            nonlocal peak, capped
            C["path_nodes"] += 1
            C["max_suffix_length"] = max(C["max_suffix_length"], len(h)-len(h0))
            peak = max(peak, len(sites))
            if len(sites) > record.get("n", 0):
                record.update(n=len(sites), prefix_length=len(h0)-1,
                              row_cut=k+1, witness=audit(h, gaps(m, H), exponent))
            p = rows[row]
            for s in moves2(p, q):
                if s not in seen_q:
                    if len(seen_q) == 2000:
                        capped = True
                        continue
                    seen_q.add(s)
                x = (p, s)
                detect(h, x, H)
                walk(row, s, h+(x,), H, sites)
            K = extend(H, p, q, k)
            if K is not None:
                x = (rows[1-row], q)
                detect(h, x, K)
                walk(1-row, q, h+(x,), K, sites | {q})
        walk(0, q0, h0, H0, frozenset())
        truth_max = max(truth_max, peak)
        C["capped_searches"] += int(capped)
        C["max_distinct_q"] = max(C["max_distinct_q"], len(seen_q))
        hist[peak] += 1

    def prefix(h, H):
        p, q = h[-1]
        C["prefixes"] += 1
        for k in range(m-1):
            two_rows(h, H, k)
        if len(h) == 4:
            return
        for s in moves2(p, q):
            x = (p, s)
            detect(h, x, H)
            prefix(h+(x,), H)
        for k, r in enumerate(cuts(p)):
            K = extend(H, p, q, k)
            if K is not None:
                x = (r, q)
                detect(h, x, K)
                prefix(h+(x,), K)

    prefix(((ident, truth),), frozenset())
    for f in (bundle, score2, moves2, counts, menu1, requirements):
        f.cache_clear()
    return truth_max

for m in (12, 13):
    rng = Random(315400+m)
    sample, seen = [], set()
    while len(sample) < 128:
        q = tuple(rng.sample(range(m), m))
        if q not in seen and sum(a < b for a, b in zip(q, q[1:])) >= 2:
            seen.add(q)
            sample.append(q)
    for exponent in (1, 2):
        C, hist, truth_hist, record = Counter(), Counter(), Counter(), {}
        for q in sample:
            truth_hist[experiment(q, exponent, C, hist, record)] += 1
            cuts.cache_clear()
        print("m", m, "seed", 315400+m, "exponent", exponent,
              "counts", dict(C), "search_max_distinct_switch_sites", sorted(hist.items()),
              "truth_max_distinct_switch_sites", sorted(truth_hist.items()),
              "best_verified_path", record, flush=True)
    gaps.cache_clear()
```
