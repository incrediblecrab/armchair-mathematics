```python
import time

DEADLINE = time.monotonic() + 865

import json
from itertools import combinations
from math import comb, factorial, gcd

ORDER_LIMIT = 20_000_000


class Deadline(Exception):
    pass


def clock():
    if time.monotonic() >= DEADLINE:
        raise Deadline


def timed(iterable):
    for item in iterable:
        clock()
        yield item


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Strict reading: G is a nontrivial simple group OF permutations, so its
# action is faithful. A one-point action of an abstract simple group does
# not qualify. Every proper H in a simple G gives a faithful transitive
# action on G/H. A fixed coset exists iff g belongs to a conjugate of H.
# Thus enlarging H can only decrease D. Equality is never a refutation.
# For C_p the only proper stabilizer is 1 and delta=(p-1)/p >= 1/2.


def prime_power(n):
    p = 2
    while p * p <= n and n % p:
        clock()
        p += 1
    if p * p > n:
        p = n
    f = 0
    while n % p == 0:
        clock()
        n //= p
        f += 1
    return (p, f) if n == 1 else None


def linear_cases(q, p, f, order):
    # Dickson's subgroup theorem for PSL(2,q): these types include every
    # maximal subgroup. Some entries need not be maximal. Multiple embeddings
    # of a type need not be conjugate, but have the same counts below.
    # Fields: type, subfield size, |H|, semisimple order bounds (divisibility),
    # and number of ambient unipotent classes met.
    z = gcd(2, q - 1)
    a, b = (q - 1) // z, (q + 1) // z
    yield "point", 0, q * a, (a,), z
    yield "split pair", 0, 2 * a, (a, 2), int(p == 2)
    yield "nonsplit pair", 0, 2 * b, (b, 2), int(p == 2)

    for s in timed(range(2, f + 1)):
        if f % s or prime_power(s) != (s, 1):
            continue
        r = p ** (f // s)
        # Intersection with PGL(2,r): PGL for quadratic extension, PSL
        # otherwise (in even characteristic they coincide).
        k = 1 if s == 2 else gcd(2, r - 1)
        yield ("subfield", r, r * (r * r - 1) // k,
               ((r - 1) // k, (r + 1) // k), 1 if s == 2 else z)

    for name, h, orders, exists in (
        ("A4", 12, (2, 3), p != 2 or f % 2 == 0),
        ("S4", 24, (2, 3, 4), q * q % 16 == 1),
        ("A5", 60, (2, 3, 5), p == 5 or q * q % 5 == 1),
    ):
        if exists and h < order:
            # For odd p dividing h the Sylow p-subgroups here are cyclic
            # of order p. Their nonidentity powers meet both ambient square
            # classes precisely when F_p contains a nonsquare of F_q.
            u = (2 if p != 2 and f % 2 else 1) if p in orders else 0
            yield name, 0, h, orders, u


def linear_classes(q):
    z = gcd(2, q - 1)
    for name, sign in (("split", -1), ("nonsplit", 1)):
        t = (q + sign) // z
        ntori = q * (q - sign) // 2
        for m in timed(range(2, t + 1)):
            if t % m:
                continue
            phi = sum(1 for i in timed(range(1, m)) if gcd(i, m) == 1)
            # Unique eigenline pair; generators of a given cyclic subgroup
            # fuse by inversion. If H contains one element of order m, its
            # powers therefore hit EVERY ambient class of that order.
            orbit = 1 if m == 2 else 2
            yield name, m, phi // orbit, ntori * orbit


def linear_sum(q, p, order, classes, bounds, u):
    z = gcd(2, q - 1)
    usize = (q * q - 1) // z
    require(1 + z * usize + sum(n * s for _, _, n, s in classes) == order,
            "PSL class sizes do not partition the group")
    terms = [row for row in timed(classes)
             if not any(t % row[1] == 0 for t in bounds)]
    if u < z:
        terms.append(("unipotent", p, z - u, usize))
    return sum(n * s for _, _, n, s in terms), terms


# The following verifier does not use class sizes, element fusion, or the
# torus order test. It builds actual projective matrices and marks x*h*x^-1
# for one x per left coset and every h in the specified stabilizer.
def finite_field(p, f):
    q = p ** f

    def add(x, y):
        if p == 2:
            return x ^ y
        if f == 1:
            return (x + y) % p
        v, place = 0, 1
        for _ in range(f):
            v += ((x % p + y % p) % p) * place
            x, y, place = x // p, y // p, place * p
        return v

    A = [[add(x, y) for y in range(q)] for x in timed(range(q))]
    neg = [row.index(0) for row in timed(A)]
    # Find X^f-c(X) for which X cycles through all nonzero residues.
    # This proves the quotient is a field and simultaneously builds its log.
    for c in timed(range(1, q)):
        if c % p == 0:
            continue
        scale = [0]
        for _ in timed(range(1, p)):
            scale.append(A[scale[-1]][c])
        log, exp = [-1] * q, []
        x = 1
        while x and log[x] < 0:
            clock()
            log[x] = len(exp)
            exp.append(x)
            x = A[(x * p) % q][scale[x // (q // p)]]
        if x == 1 and len(exp) == q - 1:
            break
    else:
        raise ArithmeticError("could not construct the finite field")
    powers = exp + exp
    M = [[powers[log[x] + log[y]] if x and y else 0 for y in range(q)]
         for x in timed(range(q))]
    inv = [0] + [exp[-log[x] % (q - 1)] for x in timed(range(1, q))]
    return A, neg, M, inv, log, c


def verify_linear(q, p, f, order, kind, r, hsize):
    A, neg, M, inv, log, modulus = finite_field(p, f)
    squares = sorted({M[x][x] for x in timed(range(1, q))})
    identity = (1, 0, 0, 1)

    def norm(a, b, c, d):
        k = inv[a or b]
        return M[k][a], M[k][b], M[k][c], M[k][d]

    def mul(x, y):
        a, b, c, d = x
        e, j, k, l = y
        return norm(A[M[a][e]][M[b][k]], A[M[a][j]][M[b][l]],
                    A[M[c][e]][M[d][k]], A[M[c][j]][M[d][l]])

    def matrices():
        # First nonzero first-row entry normalized to 1, determinant square.
        for b in timed(range(q)):
            for c in timed(range(q)):
                bc = M[b][c]
                for s in timed(squares):
                    yield 1, b, c, A[bc][s]
        for s in timed(squares):
            for d in timed(range(q)):
                yield 0, 1, neg[s], d

    def index(x):
        a, b, c, d = x
        return ((b * q + c) * q + d) if a else q ** 3 + c * q + d

    def has_order(x, n):
        y = identity
        for j in range(1, n + 1):
            y = mul(y, x)
            if y == identity:
                return j == n
        return False

    desc = {"type": kind}
    if kind in ("A4", "S4", "A5"):
        target = {"A4": 3, "S4": 4, "A5": 5}[kind]
        a = norm(0, neg[1], 1, 0)
        # All ambient involutions are conjugate. Realize a (2,3,target)
        # generating pair, checking the generated subgroup's actual size.
        for b in timed(matrices()):
            if not has_order(b, 3) or not has_order(mul(a, b), target):
                continue
            H, seen = [identity], {identity}
            i = 0
            while i < len(H):
                clock()
                for g in (a, b):
                    y = mul(H[i], g)
                    if y not in seen:
                        require(len(H) < hsize, "triangle subgroup too large")
                        seen.add(y)
                        H.append(y)
                i += 1
            if len(H) == hsize:
                desc["projective_matrix_generators"] = [a, b]
                break
        else:
            raise ArithmeticError("could not realize the exceptional subgroup")
    else:
        if kind == "nonsplit pair":
            # Pair of roots of X^2-X+t; t is chosen so neither is rational.
            bad = {A[x][neg[M[x][x]]] for x in timed(range(q))}
            t = next(v for v in timed(range(q)) if v not in bad)
            desc["stabilized_pair"] = {"roots_of": "X^2-X+t", "t": t}
        elif kind == "subfield":
            stride = (q - 1) // (r - 1)
            desc["condition"] = f"all normalized entries in F_{r}"
        elif kind == "point":
            desc["stabilized_point"] = "infinity"
        elif kind == "split pair":
            desc["stabilized_pair"] = ["zero", "infinity"]
        else:
            raise ArithmeticError("unknown subgroup type")

        def belongs(x):
            a, b, c, d = x
            if kind == "point":
                return c == 0
            if kind == "split pair":
                return (b == c == 0) or (a == d == 0)
            if kind == "subfield":
                return all(v == 0 or log[v] % stride == 0 for v in x)
            ct = M[c][t]
            # At either root z, (az+b)/(cz+d) is z or 1-z.
            return ((d == A[a][neg[c]] and b == neg[ct]) or
                    (a == neg[d] and b == A[d][ct]))

        H = []
        for x in timed(matrices()):
            if belongs(x):
                require(len(H) < hsize, "matrix stabilizer too large")
                H.append(x)

    require(0 < len(H) == hsize < order, "incorrect matrix stabilizer size")
    # Polynomial-size address space, <40 million bytes per array at the cap.
    space = q ** 3 + q ** 2
    visited, fixes = bytearray(space), bytearray(space)
    total = cosets = 0
    for x in timed(matrices()):
        total += 1
        if visited[index(x)]:
            continue
        cosets += 1
        a, b, c, d = x
        xi = norm(d, neg[b], neg[c], a)
        for h in timed(H):
            y = mul(x, h)
            j = index(y)
            require(not visited[j], "left cosets overlap")
            visited[j] = 1
            fixes[index(mul(y, xi))] = 1
    require(total == cosets * hsize == order, "coset partition has wrong size")
    D = total - fixes.count(1)
    clock()
    return D, {
        "G": f"PSL(2,{q})",
        "field": {"p": p, "f": f, "c": modulus,
                  "encoding": "base-p coefficients, constant first, modulo X^f-c(X)"},
        "H": desc, "action": "left cosets of H", "degree": cosets,
    }


# A second family: A_n on subsets and on partitions into equal-sized blocks.
# These are single A_n orbits: the corresponding S_n stabilizers contain an
# odd permutation. This part does NOT claim to cover primitive stabilizers.
def partitions(n, least=1):
    if not n:
        yield ()
    for k in timed(range(least, n + 1)):
        for tail in timed(partitions(n - k, k)):
            yield (k,) + tail


def admits_blocks(cycles, b):
    if not cycles:
        return True
    # One orbit of t blocks consumes whole point cycles. Each length must
    # be divisible by t, and their sum must be bt. Conversely, distributing
    # each cycle's letters by position modulo t constructs those blocks.
    for mask in timed(range(1 << (len(cycles) - 1))):
        packet, rest = [cycles[0]], []
        for i, length in enumerate(cycles[1:]):
            (packet if mask & (1 << i) else rest).append(length)
        t, rem = divmod(sum(packet), b)
        if not rem and all(x % t == 0 for x in packet) and admits_blocks(rest, b):
            return True
    return False


def alternating_sum(n, kind, k):
    terms = []
    total = D = 0
    for c in timed(partitions(n)):
        if (n - len(c)) % 2:
            continue
        centralizer = 1
        for i in set(c):
            m = c.count(i)
            centralizer *= i ** m * factorial(m)
        size = factorial(n) // centralizer
        total += size
        if kind == "subset":
            sums = 1
            for i in c:
                sums |= sums << i
            fixed = bool(sums & (1 << k))
        else:
            fixed = admits_blocks(c, k)
        if not fixed:
            D += size
            # At n<=11 there are at most 56 partitions, even before filtering.
            terms.append((c, size))
    require(total == factorial(n) // 2, "even cycle types have wrong mass")
    return D, terms


def block_partitions(points, b):
    if not points:
        yield ()
        return
    for tail in timed(combinations(points[1:], b - 1)):
        B = (points[0],) + tail
        left = tuple(x for x in points if x not in B)
        for rest in timed(block_partitions(left, b)):
            yield (B,) + rest


def verify_alternating(n, kind, k, order):
    points = tuple(range(n))
    g = list(points)
    total = D = 0

    def fixes_actual_point():
        if kind == "subset":
            for S in timed(combinations(points, k)):
                if all(g[x] in S for x in S):
                    return True
        else:
            for P in timed(block_partitions(points, k)):
                if all(tuple(sorted(g[x] for x in B)) in P for B in P):
                    return True
        return False

    def count(start, odd, weight):
        # Direct sum of the derangement indicator over even permutations,
        # folding only relabelings. Choose the cycle of the least remaining
        # letter: its ordered tail can be ANY l-1 other remaining letters.
        # All those choices are related by relabeling the remaining letters.
        nonlocal total, D
        clock()
        left = n - start
        if not left:
            if not odd:
                total += weight
                if not fixes_actual_point():
                    D += weight
            return
        ways = 1
        for length in timed(range(1, left + 1)):
            end = start + length
            for x in range(start, end - 1):
                g[x] = x + 1
            g[end - 1] = start
            count(end, odd ^ ((length - 1) % 2), weight * ways)
            ways *= left - length

    count(0, 0, 1)
    require(total == order, "direct even-permutation count disagrees")
    if kind == "subset":
        base = points[:k]
        degree = comb(n, k)
    else:
        base = [points[i:i + k] for i in range(0, n, k)]
        degree = factorial(n) // (factorial(k) ** (n // k) * factorial(n // k))
    return D, {"G": f"A_{n}", "letters": points, "action": kind,
               "H": {"setwise_stabilizer_of": base}, "degree": degree}


def run():
    linear_done, alternating_done, partial = [], [], []
    active = ""
    verifying = False

    def result(status, witness, note):
        checked = (
            "All prime cyclic groups analytically; PSL(2,q) point stabilizer, "
            "both torus normalizers, subfield intersection for each prime "
            "extension degree, and all existing proper A4/S4/A5 types "
            "(covers every maximal stabilizer) for completed q=" + str(linear_done)
            + "; A_n on k-subsets for 1<=k<=n/2 and on uniform block partitions "
            "for every proper nontrivial block size for completed n="
            + str(alternating_done)
        )
        if active:
            checked += f"; additionally completed in {active}: {partial}"
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        # Use group order as the cost key, in particular for direct verification.
        jobs = []
        q = 4
        while q * (q * q - 1) <= 2 * ORDER_LIMIT:
            clock()
            order = q * (q * q - 1) // gcd(2, q - 1)
            pf = prime_power(q)
            if pf and order <= ORDER_LIMIT:
                jobs.append((order, "PSL", q, *pf))
            q += 1
        n = 5
        while factorial(n) // 2 <= ORDER_LIMIT:
            clock()
            jobs.append((factorial(n) // 2, "Alt", n, 0, 0))
            n += 1

        # Simplicity theorems: PSL(2,q) for prime powers q>=4, A_n for n>=5.
        # No inference about coverage is made from the unspecified finite
        # collection in the cited bound. The order cap is a search cap only.
        for order, family, m, p, f in timed(sorted(jobs)):
            partial = []
            if family == "PSL":
                q = m
                active = f"PSL(2,{q})"
                classes = list(linear_classes(q))  # only divisors of two torus orders
                for kind, r, h, bounds, u in timed(linear_cases(q, p, f, order)):
                    require(1 <= h < order and order % h == 0, "invalid subgroup index")
                    label = kind if not r else f"{kind}({r})"
                    D, terms = linear_sum(q, p, order, classes, bounds, u)
                    if 325 * D < 89 * order:
                        verifying = True
                        direct, w = verify_linear(q, p, f, order, kind, r, h)
                        require(direct == D and 325 * direct < 89 * order,
                                "direct projective verification disagrees")
                        w.update(group_order=order, stabilizer_order=h, derangements=D,
                                 class_sum_kind_order_multiplicity_size=terms)
                        partial.append(label)
                        return result("counterexample", w, "The direct coset count is strictly below the proposed bound.")
                    partial.append(label)
                linear_done.append(q)
            else:
                n = m
                active = f"A_{n}"
                for kind in ("subset", "blocks"):
                    for k in timed(range(1, n // 2 + 1)):
                        if kind == "blocks" and (k == 1 or n % k):
                            continue
                        label = f"{kind}({k})"
                        D, terms = alternating_sum(n, kind, k)
                        if 325 * D < 89 * order:
                            verifying = True
                            direct, w = verify_alternating(n, kind, k, order)
                            require(direct == D and 325 * direct < 89 * order,
                                    "direct alternating verification disagrees")
                            w.update(group_order=order, stabilizer_order=order // w["degree"],
                                     derangements=D, class_sum_cycle_type_and_mass=terms)
                            partial.append(label)
                            return result("counterexample", w, "The direct permutation-action count is strictly below the proposed bound.")
                        partial.append(label)
                alternating_done.append(n)
            active = ""
        return result("none_found", None, "No strict violation occurred in these families; other simple groups and actions are not ruled out.")
    except Deadline:
        if verifying:
            return result("error", None, "The deadline interrupted independent verification of a candidate.")
        return result("none_found", None, "The search reached its time limit after the listed completed cases.")
    except Exception as exc:
        return result("error", None, f"Computation stopped with {type(exc).__name__}: {exc}.")


if __name__ == "__main__":
    print(json.dumps(run(), separators=(",", ":"), allow_nan=False))
```
