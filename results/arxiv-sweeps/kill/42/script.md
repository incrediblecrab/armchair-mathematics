```python
import sys
sys.dont_write_bytecode = True

import time
START = time.monotonic()
DEADLINE = START + 875  # Leave time for serialization and shutdown.

import base64
import itertools
import json
import math
import zlib
from collections import Counter, defaultdict
from functools import lru_cache


class OutOfTime(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise OutOfTime


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Letters 0,1,2 are lower factors; 3,4,5 are upper factors.
N = 4
L = 6
ID = tuple(range(N))


def inversions(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i + 1:])


def swap(p, i):
    return p[:i] + (p[i + 1], p[i]) + p[i + 2:]


PERMS = sorted(itertools.permutations(ID), key=lambda p: (inversions(p), p))
INDEX = {p: i for i, p in enumerate(PERMS)}
H = list(map(inversions, PERMS))
D = len(PERMS)
STEP = [[INDEX[swap(p, i)] for i in range(3)] for p in PERMS]
TARGETS = (INDEX[(2, 3, 0, 1)], INDEX[(3, 1, 2, 0)])


def name(w):
    return "".join(str(i + 1) for i in PERMS[w])


def kl_basis():
    # A polynomial Hecke element is a dictionary (permutation, q-degree) -> Z.
    basis = [{(0, 0): 1}]
    for v in range(1, D):
        s = next(i for i in range(3) if H[STEP[v][i]] < H[v])
        f = Counter()
        for (u, k), c in basis[STEP[v][s]].items():
            z = STEP[u][s]
            j = k + int(H[z] < H[u])
            f[u, j] += c
            f[z, j] += c  # Right multiplication by 1 + T_s.

        # Restore the degree bounds without losing scaled bar invariance:
        # q^j + q^(m-j) is symmetric about m/2 (use one copy at equality).
        for u in reversed(range(v)):
            m = H[v] - H[u]
            if m <= 0:
                continue
            for j in range(m, (m + 1) // 2 - 1, -1):
                c = f[u, j]
                if c:
                    for (z, k), a in basis[u].items():
                        f[z, k + j] -= c * a
                        if 2 * j != m:
                            f[z, k + m - j] -= c * a
        basis.append({term: c for term, c in f.items() if c})
    return basis


def verify_kl_definition(basis):
    # Independent check of the defining identities as polynomial identities.
    for v, f in enumerate(basis):
        require(f.get((v, 0)) == 1, "incorrect leading KL coefficient")
        for (u, k), c in f.items():
            require(isinstance(c, int) and k >= 0 and
                    ((u, k) == (v, 0) or 2 * k < H[v] - H[u]),
                    "incorrect KL triangularity or degree")

    # q^len(u) bar(T_u) is a product of T_s + 1 - q. Its coefficients
    # have degree at most len(u), so L+1 exact evaluations suffice below.
    for q in range(2, L + 3):
        bars = [{0: 1}]
        for u in range(1, D):
            s = next(i for i in reversed(range(3)) if H[STEP[u][i]] < H[u])
            row = Counter()
            for z, c in bars[STEP[u][s]].items():
                t = STEP[z][s]
                if H[t] < H[z]:
                    row[t] += q * c
                else:
                    row[t] += c
                    row[z] += (1 - q) * c
            bars.append(row)
        for v, f in enumerate(basis):
            lhs, rhs = [0] * D, [0] * D
            for (u, k), c in f.items():
                rhs[u] += c * q**k
                scale = c * q**(H[v] - H[u] - k)
                for z, b in bars[u].items():
                    lhs[z] += scale * b
            require(lhs == rhs, "scaled bar identity failed")


def independent(a, b):
    if a // 3 == b // 3:
        return abs(a - b) > 1
    return a % 3 != b % 3


def representatives(word=b"", lower=0, upper=0):
    # Exactly the lexicographically least word in each commutation class:
    # an appended letter may not pass a larger letter in a commuting suffix.
    if len(word) == 2 * L:
        yield word
        return
    for a in range(6):
        old = lower if a < 3 else upper
        new = STEP[old][a % 3]
        if H[new] <= H[old]:
            continue
        reject = False
        for b in reversed(word):
            if not independent(a, b):
                break
            if b > a:
                reject = True
                break
        if not reject:
            yield from representatives(word + bytes((a,)),
                                       new if a < 3 else lower,
                                       upper if a < 3 else new)


def edge(a):
    i = a % 3
    return (i + 1, i) if a < 3 else (i, i + 1)


@lru_cache(None)
def moves(x, a):
    src, dst = edge(a)
    eligible = [i for i in ID if x[i] == src]
    out = []
    for d in range(1, len(eligible) + 1):
        for chosen in itertools.combinations(eligible, d):
            y = list(x)
            for i in chosen:
                y[i] = dst
            out.append((d, tuple(y)))
    return out


@lru_cache(8192)
def advance(profile, a):
    groups = defaultdict(Counter)
    for x, count in profile:
        for d, y in moves(x, a):
            groups[d][y] += count
    return [(d, tuple(sorted(g.items()))) for d, g in groups.items()]


@lru_cache(512)
def profiles(word):
    # For a fixed half-chart monomial, count paths by the middle levels of
    # the four labeled strands. Identical profiles need just one monomial:
    # their full coefficient vectors agree for every opposite half.
    if not word:
        return {((ID, 1),): ()}
    prev = profiles(word[:-1])
    out = {p: e + (0,) for p, e in prev.items()}
    for p, e in prev.items():
        for d, new in advance(p, word[-1]):
            if new not in out:
                out[new] = e + (d,)
    return out


@lru_cache(512)
def grouped(word):
    groups = defaultdict(list)
    for p, e in profiles(word).items():
        # The occupancy multiset is determined by the exponents alone.
        groups[tuple(sorted(p[0][0]))].append((p, e))
    return groups


def search_engine(P):
    # Each M_u counts at most 2^(N*2L) path choices. The extra bits also
    # prevent carries when comparing against a multiple of a KL column.
    require(min(map(min, P)) >= 0, "negative KL specialization")
    bits = N * 2 * L + max(map(max, P)).bit_length() + 2
    mask = (1 << bits) - 1
    columns = {w: sum(P[u][w] << (bits * u) for u in range(D))
               for w in TARGETS}

    @lru_cache(None)
    def reorderings(y):
        return tuple(tuple(y[i] for i in u) for u in PERMS)

    @lru_cache(4096)
    def right_weights(profile):
        out = defaultdict(int)
        for y, count in profile:
            for u, x in enumerate(reorderings(y)):
                out[x] += count << (bits * u)
        return dict(out)

    @lru_cache(32768)
    def join(left, right):
        weights = right_weights(right)
        return sum(c * weights.get(x, 0) for x, c in left)

    @lru_cache(8192)
    def immanants(packed):
        v = [(packed >> (bits * i)) & mask for i in range(D)]
        for i in reversed(range(D)):
            v[i] -= sum(P[i][j] * v[j] for j in range(i + 1, D))
        return tuple(v)

    def classify(word):
        private = {}
        seen = set()
        # Working from the column ends transposes and reverses the suffix.
        back = bytes((a + 3) % 6 for a in reversed(word[L:]))
        rights = grouped(back)
        for hist, lefts in grouped(word[:L]).items():
            for left, e in lefts:
                tick()
                for right, f in rights.get(hist, ()):
                    m = join(left, right)
                    if m in seen:
                        continue
                    seen.add(m)
                    for w in TARGETS:
                        if w not in private:
                            c = (m >> (bits * w)) & mask
                            if c and m == c * columns[w]:
                                private[w] = e + f[::-1]
                    if len(private) == len(TARGETS):
                        return private, {}

        positive = {}
        for w in TARGETS:
            if w in private:
                continue
            k = 0
            bounds = []
            for m in seen:
                v = immanants(m)
                require(min(v) >= 0, "unexpected negative chart coefficient")
                other = sum(v) - v[w]
                require(other or not v[w], "missed private monomial")
                bounds.append((v[w], other))
                if other:
                    k = max(k, (v[w] + other - 1) // other)
            require(all(k * other >= own for own, other in bounds),
                    "positive certificate failed")
            positive[w] = k
        return private, positive

    return classify


@lru_cache(4096)
def direct_monomials(active):
    # Independent verifier: multiply the actual elementary matrices.
    # Variables of exponent zero are specialized to zero. Each entry is
    # a polynomial stored as its list of monomials, including multiplicity.
    A = [[[0] if i == j else [] for j in ID] for i in ID]
    target = 0
    for h, (a, d) in enumerate(active):
        unit = 1 << (3 * h)
        target += d * unit
        i = a if a < 3 else a - 3
        src, dst = (i + 1, i) if a < 3 else (i, i + 1)
        for row in A:
            row[dst].extend(m + unit for m in row[src])

    # In a product of four entries every exponent is <= 4, so base 8
    # addition is carry-free. Extract the coefficient in each defining M_u.
    def pairs(i):
        return {(j, k): Counter(a + b for a in A[i][j] for b in A[i + 1][k])
                for j, k in itertools.permutations(ID, 2)}

    left, right = pairs(0), pairs(2)
    values = []
    for j, k, r, s in PERMS:
        b = right[r, s]
        values.append(sum(c * b.get(target - x, 0)
                          for x, c in left[j, k].items()))
    return tuple(values)


records = {}
success_count = Counter()
first_success = {}
finished_scan = False
direct_classes = 0
covered = 0


def verify_cover(candidates, P):
    global direct_classes, covered
    # Independent enumeration of legal single-color words, without using STEP.
    red = set()
    for word in itertools.product(range(3), repeat=L):
        p = list(ID)
        for s in word:
            p[s], p[s + 1] = p[s + 1], p[s]
        if p == list(reversed(ID)):
            red.add(word)
    total = len(red)**2 * math.comb(2 * L, L)

    for word, cert in records.items():
        tick()
        require(tuple(a for a in word if a < 3) in red and
                tuple(a - 3 for a in word if a >= 3) in red,
                "illegal chart in cover")
        for w in candidates:
            exps = cert[w]
            require(len(exps) == len(word) and all(0 <= d <= N for d in exps),
                    "invalid exponent vector")
            active = tuple((a, d) for a, d in zip(word, exps) if d)
            values = list(direct_monomials(active))
            for u in reversed(range(D)):
                values[u] -= sum(P[u][v] * values[v] for v in range(u + 1, D))
            require(values[w] > 0 and all(v == w or c == 0
                                          for v, c in enumerate(values)),
                    "direct private-monomial check failed")
        direct_classes += 1

    # Transport the checked monomials by actual matrix identities. When both
    # cross products of the matrix units vanish, swapping adjacent factors
    # and their variables leaves every entry polynomial unchanged.
    exchange = set()
    for a, b in itertools.permutations(range(6), 2):
        i, j = edge(a)
        k, h = edge(b)
        if j != k and h != i:
            exchange.add((a, b))
    visited = set(records)
    pending = list(records)
    covered = len(visited)
    while pending:
        tick()
        word = pending.pop()
        for i, (a, b) in enumerate(zip(word, word[1:])):
            if (a, b) in exchange:
                z = word[:i] + bytes((b, a)) + word[i + 2:]
                if z not in visited:
                    visited.add(z)
                    pending.append(z)
                    covered += 1
    # All reached charts are legal: same-color exchanges are distant swaps,
    # and opposite-color exchanges preserve both projected words.
    require(covered == total == 236544, "incomplete exhaustive chart cover")


def run():
    global finished_scan
    basis = kl_basis()
    P = [[0] * D for _ in range(D)]
    for v, f in enumerate(basis):
        for (u, _), c in f.items():
            P[u][v] += c
    verify_kl_definition(basis)
    classify = search_engine(P)
    for word in representatives():
        tick()
        private, positive = classify(word)
        records[word] = private
        for w, k in positive.items():
            success_count[w] += 1
            first_success.setdefault(w, (list(word), k))
    finished_scan = True
    candidates = [w for w in TARGETS if not success_count[w]]
    if not candidates:
        return "none_found", None, "Both singular permutations in S4 admit chart certificates."

    verify_cover(candidates, P)
    # Include the proof, not just the permutation: each fixed-size record
    # gives a chart followed by a private exponent vector for each target.
    data = bytearray()
    for word, cert in records.items():
        data.extend(word)
        for w in candidates:
            data.extend(cert[w])
    witness = {
        "n": N,
        "w": [i + 1 for i in PERMS[candidates[0]]],
        "also_refuted": [[i + 1 for i in PERMS[w]] for w in candidates[1:]],
        "format": ("Base64 of zlib-compressed records; each record is 12 chart "
                   "bytes (0..2 lower, 3..5 upper, index 1+byte%3), then 12 "
                   "exponent bytes for each permutation in [w]+also_refuted, "
                   "in that order; close the records under commuting swaps."),
        "records": base64.b64encode(zlib.compress(data, 1)).decode("ascii"),
    }
    return ("counterexample", witness,
            "A directly verified private monomial forces a negative coefficient in every chart for each listed permutation.")


def main():
    try:
        status, witness, note = run()
    except OutOfTime:
        status, witness = "none_found", None
        note = "The time cutoff was reached before a counterexample was fully verified."
    except Exception as exc:
        status, witness = "error", None
        note = f"The computation stopped with {type(exc).__name__}: {exc}."

    extent = "all" if finished_scan else "the first"
    checked = (f"S4 only, targets 3412 and 4231: {extent} {len(records)} "
               "lexicographically ordered least representatives under commuting "
               "swaps (letters 0..2 lower, 3..5 upper); ")
    details = []
    for w in TARGETS:
        count = success_count[w]
        text = f"{name(w)}: {len(records) - count} private, {count} admitting a certificate"
        if count:
            word, k = first_success[w]
            text += f" (first chart {word}, target weight -1, all other weights {k})"
        details.append(text)
    checked += "; ".join(details)
    checked += (f"; independent obstruction recheck: {direct_classes} representatives, "
                f"{covered}/236544 raw charts reached")
    print(json.dumps({"status": status, "checked": checked, "witness": witness,
                      "note": note}, separators=(",", ":")))


if __name__ == "__main__":
    main()
```
