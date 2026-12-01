```python
import time

DEADLINE = time.monotonic() + 880

import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, prod


class Deadline(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise Deadline


D = 1 << 24       # Entry denominator for candidate generation and box endpoints.
S = 1 << 68       # Entropy bounds are integers in units of 1/S.
NODE_CAP = 100000
JS = sorted(range(1, 100), key=lambda j: (100 // gcd(j, 100), j))
CS = tuple(i * D // 64 for i in (64, 63, 62, 61, 60, 59, 58, 56, 52, 48, 40, 32, 24, 16))


def ceildiv(x, y):
    return -((-x) // y)


def log12(n, d):
    # 1 <= n/d <= 2. Use log(n/d) = 2 atanh((n-d)/(n+d)).
    z, w = n - d, n + d
    pl, pu = S * z // w, ceildiv(S * z, w)
    zl, zu = S * z * z // (w * w), ceildiv(S * z * z, w * w)
    l = u = 0
    for i in range(1, 44, 2):
        tick()
        l += pl // i
        u += ceildiv(pu, i)
        pl, pu = pl * zl // S, ceildiv(pu * zu, S)
    # z/w <= 1/3; even without the odd denominators the tail is < 3*next power.
    return 2 * l, 2 * u + 3 * pu


LOG2 = log12(2, 1)


@lru_cache(maxsize=16384)
def h(x, d):
    if x == 0:
        return S, S
    if x == d:
        return 0, 0
    e = d.bit_length() - x.bit_length()
    if (x << e) > d:
        e -= 1
    l, u = log12(d, x << e)
    l, u = l + e * LOG2[0], u + e * LOG2[1]
    return (S * (d - x) - x * u) // d, ceildiv(S * (d - x) - x * l, d)


def connected(v, edges):
    seen = {0}
    for _ in range(v):
        for i, j in edges:
            if i in seen or j in seen:
                seen.update((i, j))
    return len(seen) == v


def chromatic(v, edges):
    for k in range(2, v + 1):
        for rest in product(range(k), repeat=v - 1):
            tick()
            x = (0,) + rest
            if all(x[i] != x[j] for i, j in edges):
                return k
    raise ArithmeticError("no coloring of a simple graph by its vertices")


TRI = ((0, 1), (0, 2), (1, 2))
PAIR = TRI + ((3, 4), (3, 5), (4, 5))
SEEDS = (
    ("C5", 5, ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4))),
    ("bowtie", 5, TRI + ((0, 3), (0, 4), (3, 4))),
) + tuple(
    ("triangles+%d-matching" % t, 6, PAIR + tuple((i, i + 3) for i in range(t)))
    for t in (1, 2, 3)
)


def schedule():
    # No general finite check was reported. Start with cheap reduced targets,
    # C5, and graphs that retain a triangle after ANY single edge deletion.
    for coarse in (True, False):
        js = tuple(j for j in JS if (j % 5 == 0) == coarse)
        for name, v, edges in SEEDS:
            tick()
            yield name, v, edges, js

    for v in range(4, 7):
        pairs = tuple(combinations(range(v), 2))
        for m in range(v, len(pairs) + 1):
            for edges in combinations(pairs, m):
                tick()
                deg = tuple(sum(i in e for e in edges) for i in range(v))
                if deg != tuple(sorted(deg, reverse=True)) or not connected(v, edges):
                    continue
                # One labeling per isomorphism type, no stored graph catalogue.
                for p in permutations(range(v)):
                    tick()
                    if any(deg[i] != deg[p[i]] for i in range(v)):
                        continue
                    image = tuple(sorted((min(p[i], p[j]), max(p[i], p[j])) for i, j in edges))
                    if image < edges:
                        break
                else:
                    mask = sum(1 << pairs.index(e) for e in edges)
                    yield "v%d-mask%d" % (v, mask), v, edges, JS


def templates(n):
    # Symbols 0,1,2 mean fixed zero, a, c. Integer masses are normalized.
    for p in (32, 33, 31, 34, 30, 36, 28):
        for b in (0, 1):
            yield (p, 64 - p), ((1, 2), (2, b))
    for p in (16, 17, 15, 20, 12):
        yield (p, p, 64 - 2 * p), ((0, 1, 2), (1, 0, 2), (2, 2, 0))
    if n > 2:
        for weights in ((1,) * n, (2,) * n + (1,)):
            yield weights, tuple(tuple(1 if i == j else 2 for j in range(len(weights)))
                                 for i in range(len(weights)))


def prepare(v, edges, n):
    profiles = []
    m = len(edges)
    for w, pat in templates(n):
        tick()
        W = sum(w)
        coeff = [0] * (m + 1)
        for x in product(range(len(w)), repeat=v):
            tick()
            e = 0
            for i, j in edges:
                symbol = pat[x[i]][x[j]]
                if symbol == 0:
                    break
                e += symbol == 1
            else:
                coeff[e] += prod(w[t] for t in x)
        areas = [0, 0, 0]
        for i, wi in enumerate(w):
            for j, wj in enumerate(w):
                areas[pat[i][j]] += wi * wj
        polys = []
        for c in CS:
            tick()
            polys.append((c, tuple((e, b * c ** (m - e)) for e, b in enumerate(coeff) if b)))
        balanced = all((wi * n) % W == 0 for wi in w)
        profiles.append((w, pat, W, areas, polys, balanced))
    return profiles


def candidate(v, m, n, r, profiles):
    # Constant r and the complete balanced n-partite graphon are feasible.
    bal = min(h(r.numerator, r.denominator)[1], ceildiv(S, n))
    best = None
    for w, pat, W, areas, polys, balanced in profiles:
        tick()
        cap = W ** v * (D * r.numerator) ** m // r.denominator ** m
        for c, poly in polys:
            tick()
            if poly and poly[0][0] == 0 and poly[0][1] > cap:
                continue
            lo, hi = 0, D + 1
            while hi - lo > 1:
                tick()
                a = (lo + hi) // 2
                if sum(b * a ** e for e, b in poly) <= cap:
                    lo = a
                else:
                    hi = a
            u = ceildiv(areas[0] * S + areas[1] * h(lo, D)[1] + areas[2] * h(c, D)[1], W * W)
            if balanced:
                bal = min(bal, u)
            elif best is None or u < best[0]:
                vals = (0, lo, c)
                best = (u, w, tuple(tuple(vals[t] for t in row) for row in pat))
    return best if best is not None and best[0] < bal else None


def balanced_terms(v, edges, n, pairs):
    idx = {p: i for i, p in enumerate(pairs)}
    terms = {}
    for x in product(range(n), repeat=v):
        tick()
        powers = [0] * len(pairs)
        for i, j in edges:
            a, b = x[i], x[j]
            powers[idx[min(a, b), max(a, b)]] += 1
        key = tuple(powers)
        # Omitted monomials have nonnegative coefficients: still a lower bound.
        if key in terms or len(terms) < 512:
            terms[key] = terms.get(key, 0) + 1
    return tuple((b, tuple((i, e) for i, e in enumerate(key) if e)) for key, b in terms.items())


def fast_cover(v, m, n, r, pairs, terms, threshold):
    # Strict reading: ANY symmetric real matrix, arbitrary diagonal entries,
    # and arbitrary measurable equal parts, not just the sampled templates.
    # Density and cost depend only on this matrix and the masses, not on the
    # shapes of the parts. Closed boxes cover the continuum BETWEEN endpoints.
    cap = n ** v * (D * r.numerator) ** m // r.denominator ** m
    areas = tuple(1 if i == j else 2 for i, j in pairs)
    costcap = n * n * threshold

    @lru_cache(maxsize=2048)
    def density_lower(x):
        ans = 0
        for b, mon in terms:
            tick()
            ans += b * prod(x[i] ** e for i, e in mon)
            if ans > cap:
                break
        return ans

    dim = len(pairs)
    stack = [((0,) * dim, (D,) * dim)]
    nodes = 0
    while stack:
        tick()
        nodes += 1
        if nodes > NODE_CAP:
            return False
        lo, hi = stack.pop()
        if sum(w * h(x, D)[0] for w, x in zip(areas, hi)) > costcap:
            continue
        if density_lower(lo) > cap:
            continue
        if sum(w * h(x, D)[1] for w, x in zip(areas, lo)) <= costcap:
            return False
        i = max(range(dim), key=lambda j: hi[j] - lo[j])
        if hi[i] - lo[i] <= 1:
            return False  # Unresolved is never a certificate.
        mid = ((lo[i] + hi[i]) // 2,)
        stack.append((lo[:i] + mid + lo[i + 1:], hi))
        stack.append((lo, hi[:i] + mid + hi[i + 1:]))
    return True


# Independent checker: different log series, no density polynomial, no
# omitted assignments, and a fresh covering traversal of the whole cube.
def neglog(y, d):
    # -log(1-y/d), 0 <= y/d <= 1/2. Tail after term 72 <= (y/d)^72.
    p = q = S
    l = u = 0
    for j in range(1, 73):
        tick()
        p, q = p * y // d, ceildiv(q * y, d)
        l += p // j
        u += ceildiv(q, j)
    return l, u + q


@lru_cache(maxsize=8192)
def audit_h(x, d):
    if x == 0:
        return S, S
    z, e = x, 0
    while 2 * z < d:
        tick()
        z *= 2
        e += 1
    l, u = neglog(d - z, d)
    if e:
        ll, uu = audit_log2()
        l, u = l + e * ll, u + e * uu
    return (S * (d - x) - x * u) // d, ceildiv(S * (d - x) - x * l, d)


@lru_cache(maxsize=1)
def audit_log2():
    return neglog(1, 2)


def direct_feasible(v, edges, weights, matrix, cap):
    total = 0
    for assignment in product(range(len(weights)), repeat=v):
        tick()
        term = prod(weights[t] for t in assignment)
        for i, j in edges:
            term *= matrix[assignment[i]][assignment[j]]
            if not term:
                break
        total += term
        if total > cap:
            return False
    return True


def audit_cover(v, edges, n, r, upper):
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    weights = (1,) * n
    cap = (D * r.numerator) ** len(edges) * n ** v // r.denominator ** len(edges)
    stack = [((0, D),) * len(pairs)]
    while stack:
        tick()
        box = stack.pop()
        cost = 0
        mat = [[0] * n for _ in weights]
        for (i, j), (l, u) in zip(pairs, box):
            cost += (1 + (i != j)) * audit_h(u, D)[0]
            mat[i][j] = mat[j][i] = l
        if cost > upper * n * n or not direct_feasible(v, edges, weights, mat, cap):
            continue
        widths = [u - l for l, u in box]
        i = widths.index(max(widths))
        l, u = box[i]
        if u - l < 2:
            raise ArithmeticError("independent balanced-box certificate failed")
        mid = (u + l) // 2
        for interval in ((l, mid), (mid, u)):
            stack.append(box[:i] + (interval,) + box[i + 1:])


def verify(v, edges, k, r, w, matrix):
    tick()
    if (not all(0 <= i < j < v for i, j in edges) or len(set(edges)) != len(edges)
            or not connected(v, edges) or k < 3 or not 0 < r < 1):
        raise ValueError("invalid graph or target")
    for colors in (k - 1, k):
        possible = False
        for x in product(range(colors), repeat=v):
            tick()
            if all(x[i] != x[j] for i, j in edges):
                possible = True
                break
        if possible != (colors == k):
            raise ArithmeticError("chromatic number did not verify")
    if (not all(t > 0 for t in w) or len(matrix) != len(w)
            or any(len(row) != len(w) for row in matrix)
            or any(not 0 <= a <= D or a != matrix[j][i]
                   for i, row in enumerate(matrix) for j, a in enumerate(row))):
        raise ValueError("invalid step graphon")
    W = sum(w)
    m = len(edges)
    cap = W ** v * (D * r.numerator) ** m // r.denominator ** m
    if not direct_feasible(v, edges, w, matrix, cap):
        raise ArithmeticError("witness failed direct homomorphism sum")
    upper = ceildiv(sum(w[i] * w[j] * audit_h(a, D)[1]
                        for i, row in enumerate(matrix) for j, a in enumerate(row)), W ** 2)

    # Strict r < r_H, not merely r <= r_H. Exhibit s>r for which this same
    # graphon is feasible and costs strictly less than h(s).
    if audit_h(r.numerator, r.denominator)[0] <= upper:
        return None
    s = (1 + r) / 2
    for _ in range(160):
        tick()
        if audit_h(s.numerator, s.denominator)[0] > upper:
            break
        s = (s + r) / 2
    else:
        return None

    n = k - 1
    audit_cover(v, edges, n, r, upper)
    # A minimizer exists (cut compactness, continuity of t, and lower
    # semicontinuity of convex integral cost by finite-partition Jensen).
    # No claim that the witness itself minimizes is needed.
    return {
        "v": v, "edges": [[i + 1, j + 1] for i, j in edges], "k": k,
        "r": str(r), "s": str(s),
        "masses": [str(Fraction(t, W)) for t in w],
        "U": [[str(Fraction(a, D)) for a in row] for row in matrix],
        "cost_upper": str(Fraction(upper, S)),
        "feasible_balanced_cost_lower": str(Fraction(upper * n * n + 1, S * n * n)),
    }


def main():
    done = covers = 0
    last = "none"
    status, witness = "none_found", None
    note = "The finite candidate search found no verified strict gap."
    try:
        for name, v, edges, js in schedule():
            tick()
            k = chromatic(v, edges)
            if k < 3:
                continue
            n = k - 1
            pairs = tuple((i, j) for i in range(n) for j in range(i, n))
            profiles = prepare(v, edges, n)
            terms = None
            for j in js:
                tick()
                r = Fraction(j, 100)
                cand = candidate(v, len(edges), n, r, profiles)
                if cand is not None:
                    if terms is None:
                        terms = balanced_terms(v, edges, n, pairs)
                    u, w, matrix = cand
                    covers += 1
                    # Slack exceeds the checker's independent log-rounding errors.
                    if fast_cover(v, len(edges), n, r, pairs, terms, u + (S >> 44)):
                        witness = verify(v, edges, k, r, w, matrix)
                done += 1
                last = "%s at j=%d" % (name, j)
                if witness is not None:
                    status = "counterexample"
                    note = "The verified graphon beats every feasible balanced matrix at r and beats the constant at the displayed larger s."
                    break
            if witness is not None:
                break
    except Deadline:
        note = "The time budget expired without an independently verified counterexample."
    except Exception as exc:
        status, witness = "error", None
        note = "Search failed with %s: %s." % (type(exc).__name__, str(exc))

    checked = (
        "First %d completed nonbipartite (H,j) screens in schedule() order, last %s; "
        "r=j/100, 1<=j<=99, ordered within each pass by reduced denominator then j. "
        "C5, bowtie, and two triangles joined by matchings of sizes 1,2,3 first for "
        "multiples of 5, then for other j; thereafter connected isomorphism representatives "
        "on 4..6 vertices by v, edge count, and lexicographic degree-sorted edge list. "
        "Each screen used all templates() masses/patterns and CS cross entries with maximal "
        "feasible a on the 2^-24 grid; %d continuous balanced-box searches started, "
        "capped or unresolved boxes never counted as exclusions. Partial final screen excluded."
        % (done, last, covers)
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note},
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
```
