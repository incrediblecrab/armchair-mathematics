```python
import time

START = time.monotonic()
DEADLINE = START + 850  # Reserve time for independent verification and JSON output.

import json
from collections import deque
from itertools import combinations
from math import comb


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


def indices(mask):
    while mask:
        tick()
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def rot(mask, d, n):
    # All callers use 0 <= d <= n.
    return ((mask << d) & ((1 << n) - 1)) | (mask >> (n - d))


def pair_parity(mask, n):
    result = 0
    while mask:
        tick()
        bit = mask & -mask
        mask ^= bit
        result ^= rot(mask, bit.bit_length() - 1, n)
    return result


def necklaces(n, w, diagonal=False, target=None):
    """Minimum integer rotation of each weight-w mask, with its pair syndrome."""
    # The optional diagonal includes one contribution at 2*i for each i.
    if target is not None and target.bit_count() > comb(w, 2) + diagonal * w:
        return
    if w <= 1:
        syndrome = int(diagonal and w == 1)
        if target is None or syndrome == target:
            yield w, syndrome
        return

    # In a minimum rotation, bit 0 follows a largest cyclic gap. Fix that
    # gap's endpoints and stream its interior; only tied gaps can duplicate.
    for gap in range(n - w + 1, (n + w - 1) // w - 1, -1):
        tick()
        end = n - gap

        def fill(pos, left, mask, syndrome):
            tick()
            if left == 0:
                if target is not None and syndrome != target:
                    return
                if all(rot(mask, n - i, n) >= mask for i in indices(mask)):
                    yield mask, syndrome
                return
            if left == 1 and target is not None:
                # The last vertex b contributes b+P and optionally 2*b;
                # these positions are distinct because b is not in P.
                if (syndrome ^ target).bit_count() != w - 1 + diagonal:
                    return
            lo = max(pos + 1, end - left * gap)
            hi = min(pos + gap, end - left)
            for b in range(lo, hi + 1):
                tick()
                change = rot(mask, b, n)
                if diagonal:
                    change ^= 1 << ((2 * b) % n)
                yield from fill(b, left - 1, mask | (1 << b), syndrome ^ change)

        initial = 1 << end
        if diagonal:
            initial ^= 1 ^ (1 << ((2 * end) % n))
        yield from fill(0, w - 2, 1 | (1 << end), initial)


def poly_div(a, b):
    """Quotient and remainder in F_2[x], encoded as bits."""
    q = 0
    while a.bit_length() >= b.bit_length():
        tick()
        d = a.bit_length() - b.bit_length()
        q |= 1 << d
        a ^= b << d
    return q, a


def fixed_weight(n, w):
    if w == 0:
        yield 0
        return
    x = (1 << w) - 1
    while x < (1 << n):
        tick()
        yield x
        low = x & -x
        y = x + low
        x = y | (((x ^ y) // low) >> 2)


def annihilators(even, h, weight):
    # even*odd = 0 mod f iff odd is a multiple of f/gcd(even,f).
    if weight == 0:
        yield 0
        return
    f = (1 << h) | 1
    a, b = f, even
    while b:
        tick()
        a, b = b, poly_div(a, b)[1]
    step = poly_div(f, a)[0]
    count = 1 << (a.bit_length() - 1)
    if count <= comb(h, weight):
        x = 0
        for j in range(count):
            tick()
            if j:
                x ^= step << ((j & -j).bit_length() - 1)
            if x.bit_count() == weight:
                yield x
    else:
        for x in fixed_weight(h, weight):
            tick()
            if poly_div(x, step)[1] == 0:
                yield x


def base_words(m, w):
    # A chord through i,j has direction pi/2 + pi*(i+j)/m modulo pi.
    # No line contains three polygon vertices. Thus a sum-t direction has
    # w minus its distinct-pair count lines; a generic direction has w.
    full = (1 << m) - 1
    if m % 2:
        holes = m - w < w
        u = m - w if holes else w
        target = 0
        if holes:
            # F is the full polygon and H its holes. In the cyclic F_2 ring,
            # Q(F\H) = Q(F) + Q(H) + H*F + H^2, for unordered-pair Q.
            # Each sum in F has (m-1)/2 distinct pairs, and H*F=(u mod 2)F.
            target = full if ((m // 2 + u) & 1) else 0
        for x, _ in necklaces(m, u, holes, target):
            tick()
            yield full ^ x if holes else x
        return

    # For m=2h write the vertices as 2E and 2O+1. Odd-sum parity is E*O
    # in F_2[x]/(x^h+1); even-sum parity is Q(E)+x*Q(O) in the same ring.
    h = m // 2
    for ew in range((w + 1) // 2, min(w, h) + 1):
        tick()
        ow = w - ew
        for e, qe in necklaces(h, ew):
            tick()
            if qe.bit_count() > comb(ow, 2):
                continue
            want = rot(qe, h - 1, h)
            for o in annihilators(e, h, ow):
                tick()
                if pair_parity(o, h) != want:
                    continue
                # Choose the larger parity class as E, then the least (E,O)
                # among eligible rotations. A one-step rotation swaps classes.
                key = (e, o)
                for d in range(h):
                    tick()
                    if rot(e, d, h) == e and rot(o, d, h) < o:
                        break
                    if ew == ow and (rot(o, d + 1, h), rot(e, d, h)) < key:
                        break
                else:
                    yield (sum(1 << (2 * i) for i in indices(e)) |
                           sum(1 << (2 * i + 1) for i in indices(o)))


def hull(n, allowed, seed, auxiliary=False):
    # Strict reading: three distinct seeds for M; every added vertex must
    # belong to the selected set. Only i!=j is required, not s!=i,j.
    have = fresh = seed
    sums = 0
    while fresh and have != allowed:
        tick()
        for i in indices(fresh):
            partners = have if auxiliary else have ^ (1 << i)
            sums |= rot(partners, i, n)
        after = have
        for s in indices(have):
            after |= rot(sums, n - s, n)
        after &= allowed
        fresh = after ^ have
        have = after
    return have


def has_aux_pair(m, mask):
    for a, b in combinations(indices(mask), 2):
        tick()
        if hull(m, mask, (1 << a) | (1 << b), True) == mask:
            return True
    return False


def seeds(n, mask, period, hint):
    if hint is not None:
        a, b, c = sorted(hint)
        for y in range(b, n, period):
            tick()
            for z in range(c, n, period):
                tick()
                yield a, y, z

    # Translate a point of least residue modulo period into the first copy.
    # If multiple points tie, retain the least translated triple.
    points = list(indices(mask))
    for a in points:
        tick()
        if a >= period:
            break
        rest = [x for x in points if x != a and x % period >= a]
        for b, c in combinations(rest, 2):
            tick()
            if b % period == a:
                d = b - a
                if tuple(sorted(((a - d) % n, (c - d) % n))) < (b, c):
                    continue
            if c % period == a:
                d = c - a
                if tuple(sorted(((a - d) % n, (b - d) % n))) < (b, c):
                    continue
            yield a, b, c


def best_triple(n, mask, period, hint=None):
    best, triple = 0, None
    closed = deque(maxlen=32)
    for a, b, c in seeds(n, mask, period, hint):
        tick()
        seed = (1 << a) | (1 << b) | (1 << c)
        if any(seed & old == seed for old in closed):
            continue  # Its hull cannot beat this previously attained size.
        reached = hull(n, mask, seed)
        size = reached.bit_count()
        if size > best:
            best, triple = size, (a, b, c)
        if reached == mask:
            break
        if size > 3:
            closed.append(reached)
    return best, triple


def direct_hull(universe, n, seed):
    # Independent verifier: process points individually with ordinary sets.
    # Apply each available pair sum to a newly processed s, and each newly
    # available distinct-pair sum to every previously processed s.
    queue = list(seed)
    reached = set(seed)
    processed = []
    available = set()

    def add(r):
        r %= n
        if r in universe and r not in reached:
            reached.add(r)
            queue.append(r)

    pos = 0
    while pos < len(queue):
        tick()
        x = queue[pos]
        pos += 1
        for t in available:
            tick()
            add(t - x)
        for y in processed:
            tick()
            t = (x + y) % n
            if t not in available:
                available.add(t)
                for s in processed:
                    tick()
                    add(t - s)
                # The omitted s=x gives y, already reached.
        processed.append(x)
    return reached


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify(m, w, points, k, base_seed, rep_seed, claimed):
    require(type(m) is int and m >= 3 and type(k) is int and k >= 0,
            "invalid order or repetition")
    I = set(points)
    require(len(I) == len(points) == w and I and
            all(type(x) is int and 0 <= x < m for x in I), "invalid base")
    require(len(I) % 2 == 0, "odd generic-direction line count")
    for t in range(m):
        tick()
        # A line in this direction is identified by the orbit {i,t-i},
        # including singleton orbits and orbits with only one selected end.
        lines = {min(i, (t - i) % m) for i in I}
        require(len(lines) % 2 == 0, "odd parallel-line count")

    require(len(base_seed) == len(set(base_seed)) == 3 and set(base_seed) <= I,
            "invalid base seed")
    require(direct_hull(I, m, base_seed) == I, "base seed does not generate")
    n = (4 * k + 1) * m
    J = {j for j in range(n) if j % m in I}
    require(len(rep_seed) == len(set(rep_seed)) == 3 and set(rep_seed) <= J,
            "invalid repetition seed")
    attained = direct_hull(J, n, rep_seed)
    require(len(attained) == claimed < len(J), "incorrect claimed closure size")

    closed = deque([attained], maxlen=32)
    for a, b, c in combinations(sorted(J), 3):
        tick()
        # Every triple can be shifted by a multiple of m to have min < m.
        # This verification traversal does not use the search seed generator.
        if a >= m:
            break
        if any(a in old and b in old and c in old for old in closed):
            continue
        got = direct_hull(J, n, (a, b, c))
        require(len(got) <= claimed, "larger repeated closure in verification")
        if len(got) > 3:
            closed.append(got)

    return {"m": m, "I": sorted(I), "k": k, "N": n, "J": sorted(J),
            "base_generating_triple": base_seed,
            "maximizing_repeated_triple": rep_seed,
            "largest_repeated_triple_closure": claimed}


def cost(m, w):
    # Integer work estimates, not mathematical filters.
    if m % 2:
        return (comb(m, w) + m - 1) // m
    h = m // 2
    return sum((e + 2) * ((comb(h, e) + h - 1) // h)
               for e in range((w + 1) // 2, min(h, w) + 1))


def search(progress):
    global DEADLINE
    # Summing the even pair counts makes C(w,2) even. Together with generic
    # directions this forces w=0 mod 4, settling sizes 10 and 14 outright.
    jobs = sorted((cost(m, w), m, w) for m in range(13, 45)
                  for w in (8, 12, 16) if w <= m)
    for _, m, w in jobs:
        tick()
        progress.update(job=(m, w), count=0, pending=None, done_k=0)
        for mask in base_words(m, w):
            tick()
            progress.update(pending=mask, done_k=0)
            if not has_aux_pair(m, mask):  # Other bases are settled by Lemma 6.5.
                size, base_seed = best_triple(m, mask, m)
                if size == w:
                    for k in (1, 2, 3):
                        tick()
                        copies = 4 * k + 1
                        n = copies * m
                        repeated = sum(mask << (j * m) for j in range(copies))
                        size, rep_seed = best_triple(n, repeated, m, base_seed)
                        if size < copies * w:
                            DEADLINE = START + 892
                            progress["verifying"] = True
                            witness = verify(m, w, list(indices(mask)), k,
                                             base_seed, rep_seed, size)
                            progress["done_k"] = k
                            return witness
                        progress["done_k"] = k
            progress["count"] += 1
            progress.update(pending=None, done_k=0)
        progress["full"].append((m, w))
        progress["job"] = None
    return None


def coverage(p):
    text = ("For 13<=m<=44, sizes 10 and 14 with size<=m are excluded by "
            "parity; for k=1,2,3 all base rotation classes are settled "
            "(using Lemma 6.5 for auxiliary pairs) at these completed "
            "(m,size) pairs: " + json.dumps(p["full"], separators=(",", ":")))
    if p["job"] is not None:
        text += ("; at (m,size)=%s the first %d all-even representatives "
                 "in base_words order are also settled" % (p["job"], p["count"]))
        if p["pending"] is not None and p["done_k"]:
            text += ("; additionally k=1..%d for base bitmask %d (bit i means i)"
                     % (p["done_k"], p["pending"]))
    return text


def main():
    p = {"full": [], "job": None, "verifying": False}
    witness = None
    try:
        witness = search(p)
        if witness is None:
            status, note = "none_found", "No counterexample occurs in the completed range."
        else:
            status, note = "counterexample", "Independent line counts and closure checks confirm the witness."
    except OutOfTime:
        status = "none_found"
        note = ("Time expired during independent verification, so no witness is reported."
                if p["verifying"] else
                "The search deadline was reached without a verified counterexample.")
    except Exception as exc:
        status, note = "error", f"Search failed with {type(exc).__name__}: {exc}."
    print(json.dumps({"status": status, "checked": coverage(p),
                      "witness": witness, "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
