```python
#!/usr/bin/env python3
import time

START = time.monotonic()
DEADLINE = START + 840  # Reserve time for independent verification.

import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import factorial


N = 9
ID = tuple(range(N))  # Internally, vertices and permutation values are zero-based.


class TimeUp(Exception):
    pass


def tick():
    # The clock controls stopping only; all mathematical decisions use integers.
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def layer(d, prefix=(), remaining=ID):
    """Stream permutations of inversion number d in lexicographic order."""
    tick()
    if not remaining:
        if d == 0:
            yield prefix
        return
    k = len(remaining) - 1
    capacity = k * (k - 1) // 2
    for i, x in enumerate(remaining):
        if i > d:
            break
        if d - i <= capacity:
            yield from layer(d - i, prefix + (x,), remaining[:i] + remaining[i + 1:])


def contains_312(w):
    peak = w[0]
    for j in range(1, N - 1):
        if any(w[j] < x < peak for x in w[j + 1:]):
            return True
        peak = max(peak, w[j])
    return False


def swap(p, i):
    return p[:i] + (p[i + 1], p[i]) + p[i + 2:]


@lru_cache(maxsize=16384)
def word(w):
    p = list(w)
    steps = []
    for end in range(N - 1, 0, -1):
        for j in range(end):
            if p[j] > p[j + 1]:
                p[j], p[j + 1] = p[j + 1], p[j]
                steps.append(j)
    return tuple(reversed(steps))


def lower(w):
    """Stream (x, length(x)) for x <= w, without an interval or visited set."""
    steps = word(w)

    def visit(i, x, length):
        tick()
        if i == len(steps):
            yield x, length
            return
        s = steps[i]
        # For u < us, [e,us] consists of the disjoint pairs {x,xs}
        # with x <= u and x < xs (Bruhat lifting property).
        if x[s] < x[s + 1]:
            yield from visit(i + 1, x, length)
            yield from visit(i + 1, swap(x, s), length + 1)

    yield from visit(0, ID, 0)


# Pack the prefix ranks #{k <= i : w[k] <= j} into five-bit fields.
# Each rank is in [0,9], so biased subtraction cannot carry or borrow
# between fields. Bruhat comparison is componentwise reverse rank comparison.
GUARDS = sum(16 << (5 * k) for k in range(N * N))
RANK_UNIT = tuple(
    tuple(sum(1 << (5 * (i * N + j)) for i in range(k, N) for j in range(x, N))
          for x in ID)
    for k in ID
)


@lru_cache(maxsize=16384)
def ranks(p):
    return sum(RANK_UNIT[i][x] for i, x in enumerate(p))


def below(x, w):
    return ((GUARDS + ranks(x) - ranks(w)) & GUARDS) == GUARDS


@lru_cache(maxsize=4096)
def smooth(w):
    # Type-A smoothness criterion: all interval KL polynomials are 1
    # when the upper permutation avoids both 3412 and 4231.
    for i, j, k, l in combinations(ID, 4):
        if w[k] < w[l] < w[i] < w[j] or w[l] < w[j] < w[k] < w[i]:
            return False
    return True


def correction_terms(w):
    steps = word(w)
    s = steps[-1]
    t = swap(w, s)
    for z, length in lower(t):
        tick()
        gap = len(steps) - 1 - length
        if gap % 2 and z[s] > z[s + 1]:
            p = kl(z, t)
            i = (gap - 1) // 2
            if i < len(p) and p[i]:
                yield z, i + 1, p[i]


@lru_cache(maxsize=512)
def short_corrections(w):
    terms = []
    for term in correction_terms(w):
        tick()
        if len(terms) == 32:
            return None  # Stream instead; never retain an unbounded row.
        terms.append(term)
    return tuple(terms)


def add_shifted(dst, src, shift, scale):
    for i, c in enumerate(src):
        dst[i + shift] += scale * c


@lru_cache(maxsize=32768)
def kl(x, w):
    """Ordinary right-descent KL recurrence; coefficients in ascending degree."""
    tick()
    if x == w:
        return (1,)
    if not below(x, w):
        return ()
    steps = word(w)
    d = len(steps) - len(word(x))
    if d <= 2 or smooth(w):
        return (1,)
    s = steps[-1]
    t, xs = swap(w, s), swap(x, s)
    down = int(x[s] > x[s + 1])
    out = [0] * (d + 1)
    add_shifted(out, kl(xs, t), 1 - down, 1)
    add_shifted(out, kl(x, t), down, 1)
    terms = short_corrections(w)
    for z, shift, mu_coeff in correction_terms(w) if terms is None else terms:
        tick()
        if below(x, z):
            add_shifted(out, kl(x, z), shift, -mu_coeff)
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


@lru_cache(maxsize=8192)
def marked_types(p):
    # Relabeling vertices preserves cuts if it preserves the marked vertex.
    seen = set()
    sizes = []
    endpoints = {}
    for i in ID:
        if i in seen:
            continue
        cycle = []
        j = i
        while j not in seen:
            seen.add(j)
            cycle.append(j)
            j = p[j]
        sizes.append(len(cycle))
        for v in (0, N - 1):
            if v in cycle:
                endpoints[v] = len(cycle)
    sizes.sort()
    result = []
    for v in (0, N - 1):
        b = endpoints[v]
        others = sizes.copy()
        others.remove(b)
        result.append((b, tuple(others)))
    return tuple(result)


def partitions(n, cap):
    tick()
    if n == 0:
        yield ()
        return
    for i in range(min(n, cap), 0, -1):
        for tail in partitions(n - i, i):
            yield (i,) + tail


def multiplicity_factor(parts, minimum):
    result = 1
    for size, count in Counter(parts).items():
        if size >= minimum:
            result *= factorial(count)
    return result


@lru_cache(maxsize=96)
def signed_row(signature):
    # Strict reading: v starts the distinguished path, even when a also
    # occurs in mu. Only equal-length OTHER paths of length >= 2 are ordered.
    # An unmarked whole cycle used as one path has c choices of start.
    b, others = signature
    cycle_count = 1 + len(others)
    row = defaultdict(int)

    def extend(i, a, parts, ways):
        tick()
        if i == len(others):
            mu = tuple(sorted(parts, reverse=True))
            exponent = N - 1 - len(mu) + N - cycle_count
            signed = -ways if exponent % 2 else ways
            row[a, mu] += signed * multiplicity_factor(mu, 2)
            return
        c = others[i]
        for block in partitions(c, c):
            # Choose a start and a sequence of lengths, then forget which of
            # the k path starts was chosen first. Cycles themselves are labeled.
            k = len(block)
            cuts = c * factorial(k - 1) // multiplicity_factor(block, 1)
            extend(i + 1, a, parts + block, ways * cuts)

    for a in range(1, b + 1):
        for block in partitions(b - a, b - a):
            # On the marked cycle the first start and first length are fixed.
            ways = factorial(len(block)) // multiplicity_factor(block, 1)
            extend(0, a, block, ways)
    return tuple(row.items())


def search_w(w):
    # Each endpoint has at most sum_{k=0}^8 p(k) = 67 marked types,
    # and likewise at most 67 (a,mu) keys. No permutation interval is stored.
    bins = (defaultdict(int), defaultdict(int))
    trivial = smooth(w)
    length = len(word(w))
    for x, lx in lower(w):
        tick()
        weight = 1 if trivial or length - lx <= 2 else sum(kl(x, w))
        for bucket, sig in zip(bins, marked_types(x)):
            bucket[sig] += weight

    negative = None
    for v, bucket in zip((0, N - 1), bins):
        totals = defaultdict(int)
        for sig, weight in bucket.items():
            tick()
            for key, g in signed_row(sig):
                totals[key] += weight * g
        # A missing key has no contributing cuts and has sum exactly zero.
        for (a, mu), value in totals.items():
            if value < 0 and negative is None:
                negative = (v, a, mu, value)
    return negative


def verify(w, v, a, mu):
    """Independent interval generation, defining KL equations, and literal cuts."""
    if (sorted(w) != list(ID) or v not in (0, N - 1) or not 1 <= a <= N
            or any(t < 1 for t in mu) or sum(mu) != N - a
            or tuple(sorted(mu, reverse=True)) != mu):
        raise ValueError("candidate outside the conjecture's domain")

    @lru_cache(maxsize=8192)
    def prefixes(p):
        return tuple(tuple(sorted(p[:k])) for k in range(1, N + 1))

    @lru_cache(maxsize=8192)
    def inversions(p):
        return sum(p[i] > p[j] for i in ID for j in range(i + 1, N))

    def between(lo):
        # Sorted-prefix characterization of lo <= p <= w.
        low, high = prefixes(lo), prefixes(w)

        def grow(prefix, remaining):
            tick()
            k = len(prefix)
            if not remaining:
                yield prefix
                return
            for i, x in enumerate(remaining):
                nxt = prefix + (x,)
                if all(l <= y <= h for l, y, h in zip(low[k], sorted(nxt), high[k])):
                    yield from grow(nxt, remaining[:i] + remaining[i + 1:])

        yield from grow((), ID)

    @lru_cache(maxsize=32768)
    def rpoly(x, y):
        tick()
        if x == y:
            return (1,)
        if any(i > j for u, t in zip(prefixes(x), prefixes(y)) for i, j in zip(u, t)):
            return ()
        s = next(i for i in range(N - 2, -1, -1) if y[i] > y[i + 1])
        ys, xs = swap(y, s), swap(x, s)
        if x[s] > x[s + 1]:
            return rpoly(xs, ys)
        p, q = rpoly(x, ys), rpoly(xs, ys)
        out = [0] * (1 + max(len(p), len(q)))
        for i, c in enumerate(p):
            out[i] -= c
            out[i + 1] += c
        for i, c in enumerate(q):
            out[i + 1] += c
        return tuple(out)

    @lru_cache(maxsize=8192)
    def defining_p(x):
        tick()
        if x == w:
            return (1,)
        # q^d P_xw(1/q) = sum_{x<=z<=w} R_xz(q) P_zw(q).
        # The left side vanishes through degree h, and deg P_xw <= h.
        h = (inversions(w) - inversions(x) - 1) // 2
        out = [0] * (h + 1)
        for z in between(x):
            tick()
            if z == x:
                continue
            r, p = rpoly(x, z), defining_p(z)
            for i in range(min(len(r), h + 1)):
                for j in range(min(len(p), h + 1 - i)):
                    out[i + j] -= r[i] * p[j]
        return tuple(out)

    orders = 1
    for size in range(2, N + 1):
        orders *= factorial(mu.count(size))
    other_vertices = tuple(i for i in ID if i != v)

    def direct_g(p):
        hits = 0
        # Cutting the incoming edge at each start determines the edge subset.
        for extra in combinations(other_vertices, len(mu)):
            tick()
            starts = (v,) + extra
            lengths = []
            for start in starts:
                cur, size = p[start], 1
                while cur not in starts:
                    tick()
                    cur, size = p[cur], size + 1
                lengths.append(size)
            # A cycle with no cut is exactly a cycle not visited by these paths.
            if (sum(lengths) == N and lengths[0] == a
                    and tuple(sorted(lengths[1:], reverse=True)) == mu):
                hits += 1
        sign = -1 if (N - 1 - len(mu) + inversions(p)) % 2 else 1
        return sign * hits * orders

    total = 0
    for x in between(ID):
        tick()
        g = direct_g(x)
        if g:
            total += sum(defining_p(x)) * g
    return total


def main():
    global DEADLINE
    count, last = 0, None
    verifying = False

    def result(status, note, witness=None):
        checked = (
            f"n=9; both endpoints, every a and every partition of 9-a; "
            f"first {count} permutations containing 312 in increasing "
            f"(inversion number, lexicographic one-line permutation) order"
        )
        if last is not None:
            checked += f", through {last} inclusive"
        return dict(status=status, checked=checked, witness=witness, note=note)

    try:
        # Start beyond the reported n<=8 range. Short reduced words first;
        # skip the known 312-avoiding family without counting it as checked.
        for d in range(N * (N - 1) // 2 + 1):
            tick()
            for w in layer(d):
                tick()
                if not contains_312(w):
                    continue
                bad = search_w(w)
                if bad is not None:
                    verifying = True
                    DEADLINE = START + 895
                    v, a, mu, value = bad
                    direct = verify(w, v, a, mu)
                    if direct != value or direct >= 0:
                        raise ArithmeticError(
                            f"verification disagreed (search {value}, direct {direct})"
                        )
                count += 1
                one_line = [i + 1 for i in w]
                last = (d, one_line)
                if bad is not None:
                    witness = dict(n=N, v=v + 1, a=a, mu=list(mu), w=one_line, sum=direct)
                    return result("counterexample", "Independent recomputation confirmed the negative sum.", witness)
        return result("none_found", "The search exhausted the selected n=9 family.")
    except TimeUp:
        if verifying:
            return result("error", "Independent verification timed out, so no witness is reported.")
        return result("none_found", "The search reached its time limit; only completed permutations are counted.")
    except Exception as exc:
        return result("error", f"Computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
