```python
from collections import Counter
from itertools import product
from math import gcd, isqrt, prod
from operator import mul


def insert(basis, x):
    while x:
        j = x.bit_length() - 1
        if j not in basis:
            basis[j] = x
            return
        x ^= basis[j]


def kernel_generators(code):
    # Since 0 belongs to C, every translation stabilizing C belongs to C.
    possible = set(code) - {0}
    known = {0}
    generators = []
    while possible:
        x = next(iter(possible))
        witness = next((c for c in code if (c ^ x) not in code), None)
        if witness is None:
            # Containment x+C <= C is equality because translation is injective.
            generators.append(x)
            new = {x ^ y for y in known}
            known.update(new)
            possible.difference_update(new)
        else:
            possible = {y for y in possible if (witness ^ y) in code}
    return generators


def audit(name, p, params, s, q):
    m = 1 << s
    b = m // 2
    orders = (m,) + tuple(m // d for d in q)
    vranges = tuple(range(o) for o in orders[1:])

    # The canonical additive generator columns have first entry 1; the
    # remaining entries independently traverse the indicated ideals.
    grid = list(product(*(range(0, m, d) for d in q)))
    n = len(grid)
    N = n * b
    t = sum((s - i) * ti for i, ti in enumerate(params)) - 1
    canonical_q = tuple(1 << i for i, ti in enumerate(params)
                        for _ in range(ti - (i == 0)))
    actual_type = tuple(orders.count(m >> i) for i in range(s))
    family = (s == len(params) >= 1 and params[0] >= 1
              and all(isinstance(ti, int) and ti >= 0 for ti in params)
              and q == canonical_q and actual_type == params)

    # One byte per additive coordinate, with bit h its Gray coordinate.
    # Only the low b bits of each byte are coordinates (b is 4 or 8 here).
    gray = [sum(((((w >> (s - 1)) + (w & h).bit_count()) & 1) << h)
                for h in range(b)) for w in range(m)]
    tables = [bytes(gray[(u + w) % m] for w in range(256)) for u in range(m)]

    def residues(points, v):
        return bytes(sum(map(mul, a, v)) % m for a in points)

    def word(base, u):
        return int.from_bytes(base.translate(tables[u]), "little")

    # Exact spanning shortcut. In F_2[z], bit j of an integer E is the
    # coefficient of z^(2^j) in (1+z)^E, by binary factorization. Use the
    # unreduced sum for E: reduction mod m does not change the required bits.
    # A message bit X of weight d (2^k in u, q_i*2^k in v_i) contributes a
    # factor 1 + X*((1+z)^(a*d)-1), with a=1 for u. Its X term is divisible
    # by z^d. Thus in every Gray coordinate, Boolean monomials of message
    # bits have total weight <= b. Each monomial coefficient vector is the
    # XOR of evaluations at its submasks. Consequently the following small
    # set of FULL rows spans all rows, with no sampling assumption.
    span = {}
    for v in product(*vranges):
        room = b - sum(map(mul, q, v))
        if room >= 0:
            base = residues(grid, v)
            for u in range(room + 1):
                insert(span, word(base, u))
    rank = len(span)

    # Retain all bytes containing an echelon pivot. This coordinate projection
    # is linear and injective on the entire span, hence preserves x+C=C exactly.
    points = [grid[i] for i in sorted({j // 8 for j in span})]
    code = {}
    distances = Counter()
    for v in product(*vranges):
        base = residues(points, v)
        d = gcd(m, *map(mul, q, v))
        fiber = n // (m // d)
        for u in range(m):
            code[word(base, u)] = (u, v)

            # For this message DIFFERENCE, additive differences traverse the
            # coset u+d*Z_m uniformly. A difference 0 or b gives respectively
            # 0 or b unequal Gray bits; otherwise the low digits differ, so
            # exactly half the h give unequal bits, regardless of the baseword.
            n0 = fiber if u % d == 0 else 0
            nb = fiber if (u - b) % d == 0 else 0
            distances[b * nb + (b // 2) * (n - n0 - nb)] += 1

    complement = all((gray[w] ^ gray[(w + b) % m]) == (1 << b) - 1
                     for w in range(m))
    size_ok = len(code) == prod(orders) == 2 * N
    gh = (size_ok and 0 in code and complement
          and distances == Counter({0: 1, N // 2: 2 * N - 2, N: 1}))
    reduced = s >= 2 and params[0] >= 2
    nonlinear = 0 in code and len(code) != (1 << rank)
    generators = kernel_generators(code)
    k = len(generators)

    # Independent inequivalence certificate: partition coordinates by equality
    # of their evaluations on K(C), then rank the span restricted to each part.
    # Binary monomial maps are permutations. For equivalent codes containing
    # zero, their kernels AND spans are permuted: the translating vector lies
    # in the target code and in the permuted source code. Thus the multiset
    # of (part size, restricted rank) cannot change under the quoted equivalence.
    parts = [int.from_bytes(bytes([(1 << b) - 1]) * n, "little")]
    for x in generators:
        u, v = code[x]
        full = word(residues(grid, v), u)
        parts = [piece for part in parts for piece in (part & full, part & ~full)
                 if piece]
    profile = Counter()
    for part in parts:
        restricted = {}
        for row in span.values():
            insert(restricted, row & part)
        profile[part.bit_count(), len(restricted)] += 1

    length_ok = t >= 3 and N == p ** t
    print(f"{name}: s={s}, parameters={params}, generator orders={orders}, "
          f"computed type={actual_type}, canonical family={family}")
    print(f"  additive length={n}, binary length={N}, t={t}, "
          f"length condition={length_ok}, distinct words={len(code)}")
    print(f"  contains zero={0 in code}, complement closed={complement}, "
          f"distances from each word={dict(sorted(distances.items()))}, GH={gh}")
    print(f"  reduced={reduced}, nonlinear={nonlinear}, rank={rank}, "
          f"kernel dimension={k}, kernel size={1 << k}")
    print(f"  (kernel part size, restricted rank): multiplicity = "
          f"{dict(sorted(profile.items()))}")
    return family and length_ok and gh, N, (rank, k), profile, reduced and nonlinear


def main():
    p = 2
    prime = p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
    print(f"Common prime p={p}, primality check={prime}")
    pa, pb = (3, 4, 0), (2, 1, 2, 2)
    a, na, ka, fa, ra = audit("A", p, pa, 3, (1, 1, 2, 2, 2, 2))
    b, nb, kb, fb, rb = audit("B", p, pb, 4, (1, 2, 4, 4, 8, 8))
    if not (prime and a and b and na == nb and ka == kb):
        print("VERDICT: DOES-NOT-REFUTE")
    elif fa != fb:
        print("The kernel-part rank profiles differ, ruling out affine monomial equivalence.")
        print("VERDICT: REFUTES")
    elif ra and rb and pa != pb:
        print("Distinct nonlinear reduced representatives are inequivalent by the supplied Corollary 7.8.")
        print("VERDICT: REFUTES")
    else:
        print("Reason: the computed invariants do not settle equivalence.")
        print("VERDICT: UNDECIDED")


if __name__ == "__main__":
    main()
```
