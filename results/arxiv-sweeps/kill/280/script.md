```python
import time

DEADLINE = time.monotonic() + 870  # Leave time for unwinding and JSON output.

import json
from itertools import product
from math import comb


# Increasing normalized search size. Both cases are inside the conjectured range.
CASES = ((2, 3), (3, 2))
MODULUS = {(2, 3): (1, 1, 0, 1), (3, 2): (1, 0, 1)}
PROFILE = (2, 2, 1, 1, 1, 1)
IDENTITY = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))


class TimeLimit(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeLimit


def require(condition, message):
    if not condition:
        raise ValueError(message)


def table(Q, f):
    require(Q <= 9, "field table exceeds its fixed size bound")
    return tuple(tuple(f(x, y) for y in range(Q)) for x in range(Q))


def search_arithmetic(q, m):
    if (q, m) == (2, 3):
        def add(x, y):
            return x ^ y

        def mul(x, y):
            z = 0
            for _ in range(3):
                if y & 1:
                    z ^= x
                y >>= 1
                x <<= 1
                if x & 8:
                    x ^= 0b1011
            return z
    elif (q, m) == (3, 2):
        def add(x, y):
            return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)

        def mul(x, y):
            a, b = x % 3, x // 3
            c, d = y % 3, y // 3
            return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)
    else:
        raise ValueError("unsupported search field")
    return table(q**m, add), table(q**m, mul)


def verify(w):
    # Independent verifier: rebuild arithmetic by polynomial long division,
    # enumerate actual block vectors, and count their intersections with H.
    q, m, k = w["q"], w["m"], w["k"]
    ns, G, f = w["block_dimensions"], w["generator_rows"], w["modulus_low_first"]
    require((q, m) in CASES and q in (2, 3) and m >= 2, "wrong field parameters")
    Q, N = q**m, sum(ns)
    require(k == 4 and tuple(ns) == PROFILE, "wrong search profile")
    require(ns and all(1 <= n <= m for n in ns) and min(k, N - k) >= 4,
            "inadmissible dimensions")
    M = sum((q**n - 1) // (q - 1) for n in ns)
    require(w["M"] == M and M > Q + 1, "not a strict violation of the bound")
    require(len(f) == m + 1 and f[-1] == 1 and all(0 <= c < q for c in f),
            "invalid field polynomial")
    # In degrees two and three over a prime field, no root means irreducible.
    for a in range(q):
        require(sum(c * a**i for i, c in enumerate(f)) % q != 0,
                "reducible field polynomial")
    require(len(G) == k and all(len(row) == N for row in G), "wrong matrix shape")
    require(all(type(x) is int and 0 <= x < Q for row in G for x in row),
            "invalid field element")
    require(all(G[i][j] == int(i == j) for i in range(k) for j in range(k)),
            "missing identity columns certifying the full field span")

    digits = tuple(tuple(x // q**i % q for i in range(m)) for x in range(Q))

    def pack(coeffs):
        return sum((c % q) * q**i for i, c in enumerate(coeffs))

    def poly_mul(x, y):
        p = [0] * (2 * m - 1)
        for i, a in enumerate(digits[x]):
            for j, b in enumerate(digits[y]):
                p[i + j] += a * b
        for d in range(len(p) - 1, m - 1, -1):
            lead = p[d]
            p[d] = 0
            for j in range(m):
                p[d - m + j] -= lead * f[j]
        return pack(p[:m])

    A = table(Q, lambda x, y: pack(a + b for a, b in zip(digits[x], digits[y])))
    T = table(Q, poly_mul)
    cols = tuple(zip(*G))
    blocks = []
    pos = 0
    for n in ns:
        blocks.append(cols[pos:pos + n])
        pos += n

    def span(block):
        for coeffs in product(range(q), repeat=len(block)):
            tick()
            v = [0] * k
            for c, col in zip(coeffs, block):
                for j, x in enumerate(col):
                    v[j] = A[v[j]][T[c][x]]
            yield any(coeffs), v

    for block in blocks:
        for nontrivial, v in span(block):
            require(not nontrivial or any(v), "block lacks its prescribed dimension")

    # Strict reading: all linear F_Q-hyperplanes through zero; sum the F_q
    # dimensions separately, even if a vector occurs in more than one block.
    dimension = {q**d: d for d in range(m + 1)}
    worst = seen = 0
    for code in range(1, Q**k):
        tick()
        h = tuple(code // Q**j % Q for j in range(k))
        if next(x for x in h if x) != 1:
            continue
        seen += 1
        total = 0
        for block in blocks:
            count = 0
            for _, v in span(block):
                s = 0
                for a, b in zip(h, v):
                    s = A[s][T[a][b]]
                count += (s == 0)
            require(count in dimension, "invalid intersection cardinality")
            total += dimension[count]
        require(total <= k - 1, "independent verifier found a violating hyperplane")
        worst = max(worst, total)
    require(seen == (Q**k - 1) // (Q - 1), "incomplete verification of hyperplanes")
    return worst


def column_count(q, m):
    Q = q**m
    return (Q - q)**2 * (Q - 1)


def search(q, m, resolved):
    Q = q**m
    A, T = search_arithmetic(q, m)
    M = sum((q**n - 1) // (q - 1) for n in PROFILE)
    require(M > Q + 1 and min(4, sum(PROFILE) - 4) >= 4 and max(PROFILE) <= m,
            "ineligible search case")

    # If the first two block bases together were F_Q-dependent, a hyperplane
    # would contain both blocks and contribute at least four. Thus use I_4.
    # In either coordinate pair, each singleton must have F_q-independent
    # coordinates: otherwise an F_q-rational line in that pair, extended over
    # F_Q and joined to the whole other pair, gives a violating hyperplane.
    #
    # GL_2(q) in either pair preserves its double block. Verify that every
    # allowed slope is in the orbit of alpha (encoded by q). Thus independent
    # pair transformations and pair scalings put the first singleton at
    # (1,alpha,1,alpha). Restore each scaled double block by ONE scalar for
    # the whole block: U -> sU preserves its intersection dimension with
    # every F_Q-linear H. No arbitrary rescaling within a double block is used.
    for slope in range(q, Q):
        for a, b, c, d in product(range(q), repeat=4):
            tick()
            if (a * d - b * c) % q:
                x, y = A[a][T[b][q]], A[c][T[d][q]]
                if x and y == T[slope][x]:
                    break
        else:
            raise ValueError("first-singleton orbit reduction is not exhaustive")

    # Scale each remaining singleton to first coordinate 1. Coincident
    # projective singletons are impossible: their line and a double block
    # lie in a hyperplane. The last three equal-sized blocks can be sorted.
    K = column_count(q, m)

    def column(i):
        u, b = divmod(i, Q - q)
        a, c = divmod(u, Q - 1)
        return (1, q + a, 1 + c, T[1 + c][q + b])

    # Kernel dimension of (s,t) -> xs+yt on F_q^2.
    def nullity(x, y):
        if not x and not y:
            return 2
        return int(not x or y in T[x][:q])

    kernel = table(Q, nullity)

    def contains(h, v):
        s = 0
        for a, b in zip(h, v):
            s = A[s][T[a][b]]
        return s == 0

    def normals():
        for pivot in range(4):
            for suffix in product(range(Q), repeat=3 - pivot):
                tick()
                yield (0,) * pivot + (1,) + suffix

    def visit(tail, lo):
        tick()
        left = 4 - len(tail)
        guards = []
        for h in normals():
            s = kernel[h[0]][h[1]] + kernel[h[2]][h[3]]
            s += sum(contains(h, v) for v in tail)
            if s >= 4:
                resolved[q, m] += comb(K - lo, left)
                return None
            if left and s == 3 and len(guards) < 64:
                guards.append(h)

        if not left:
            witness = {
                "q": q, "m": m, "k": 4, "block_dimensions": list(PROFILE),
                "modulus_low_first": list(MODULUS[q, m]),
                "encoding": "The base-q digits are polynomial coefficients, constant first.",
                "generator_rows": [list(r) for r in zip(*(IDENTITY + tail))],
                "M": M,
            }
            witness["max_intersection_sum"] = verify(witness)
            resolved[q, m] += 1
            return witness

        # A saturated H rejects a new column immediately. The cap only
        # affects speed: every uncaught extension gets a full hyperplane scan
        # before it can be extended again. This also prunes any dependent four.
        for i in range(lo, K - left + 1):
            tick()
            v = column(i)
            for h in guards:
                tick()
                if contains(h, v):
                    resolved[q, m] += comb(K - i - 1, left - 1)
                    break
            else:
                found = visit(tail + (v,), i + 1)
                if found is not None:
                    return found
        return None

    return visit((column(0),), 1)


def main():
    resolved = {case: 0 for case in CASES}
    status, witness = "none_found", None
    note = "Both specified profiles were exhausted up to the incidence-preserving normalizations."
    try:
        for q, m in CASES:
            tick()
            found = search(q, m, resolved)
            if found is not None:
                status, witness = "counterexample", found
                note = "Independent span enumeration verified every hypothesis and the strict violation."
                break
            require(resolved[q, m] == comb(column_count(q, m) - 1, 3),
                    "normalized range accounting mismatch")
    except TimeLimit:
        note = "The wall-time guard stopped the search; only resolved lexicographic prefixes are counted."
    except Exception as exc:
        status, witness = "error", None
        note = "Search error ({}): {}.".format(type(exc).__name__, str(exc).rstrip("."))

    checked = (
        "k=4, n=(2,2,1,1,1,1), [I4 | C0 Ci Cj Cl]; "
        "C=(1,a,c,c*b) indexed from 0 in lexicographic (a,c,b) order, "
        "q<=a,b<Q, 1<=c<Q, with base-q polynomial encoding modulo "
        "X^3+X+1 for q=2 and X^2+1 for q=3; "
        "resolved initial lexicographic triples 1<=i<j<l<(Q-q)^2*(Q-1), "
        "including completions excluded by prefix violations: "
        + "; ".join("(q,m)=({},{}): first {} of {}".format(
            q, m, resolved[q, m], comb(column_count(q, m) - 1, 3)
        ) for q, m in CASES)
    )
    print(json.dumps({"status": status, "checked": checked, "witness": witness, "note": note}))


if __name__ == "__main__":
    main()
```
