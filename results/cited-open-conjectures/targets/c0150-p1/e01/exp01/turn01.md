```python
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod
from operator import mul

def census(n):
    p = (1 << 61) - 1
    u = [0] + [pow(1 - (1 << k), -1, p) for k in range(1, n + 1)]
    size, shape, factor, kernel = [], [], [], []
    end = [0]

    # Child multisets in nondecreasing rooted-type ID order.
    def forests(weight, last):
        if weight == 0:
            yield ()
            return
        stop = min(last + 1, end[min(weight, len(end) - 1)])
        for i in range(stop):
            for prefix in forests(weight - size[i], i):
                yield prefix + (i,)

    # Entry j is the coefficient of z^(j+1) in the conditional polynomial.
    @cache
    def conditional(children):
        if not children:
            return (1,)
        a, b = conditional(children[:-1]), factor[children[-1]]
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return tuple(x % p for x in out)

    for s in range(1, n // 2 + 1):
        for children in forests(s - 1, end[-1] - 1):
            f = conditional(children)
            assert len(f) == s
            total = sum(map(mul, f, u[1:])) % p
            b = (total,) + tuple(-x for x in f)
            size.append(s)
            shape.append(tuple(shape[i] for i in children))
            factor.append(b)
            # Entry k-1 is L(z^k (total-F(z))).
            kernel.append(tuple(sum(map(mul, b, u[k:k+s+1])) % p
                                for k in range(1, n - s + 1)))
        end.append(len(size))

    def attach(f, i):
        return sum(map(mul, f, kernel[i])) % p

    def classes():
        # Unique centroid: every branch contains strictly fewer than n/2 vertices.
        for ch in forests(n - 1, end[(n - 1) // 2] - 1):
            yield attach(conditional(ch[:-1]), ch[-1]), ("V", ch)
        # Two centroids: join an unordered pair of equal-sized rooted halves.
        if n % 2 == 0:
            for i in range(end[-2], end[-1]):
                f = tuple(-x for x in factor[i][1:])
                for j in range(i, end[-1]):
                    yield attach(f, j), ("E", i, j)

    star = sum((-1)**j * comb(n-1, j) * u[j+1] * pow(u[1], n-1-j, p)
               for j in range(n)) % p
    assert attach(conditional((0,) * (n-2)), 0) == star

    seen, tied = set(), set()
    counts = {"V": 0, "E": 0}
    for value, desc in classes():
        counts[desc[0]] += 1
        if value in seen:
            tied.add(value)
        seen.add(value)
    assert sum(counts.values()) == {18: 123867, 19: 317955, 20: 823065}[n]
    digest = sha256()
    for value in sorted(seen):
        digest.update(value.to_bytes(8, "big"))
    print("order", n, "centroid_counts", counts, "distinct_residues", len(seen),
          "tied_buckets", len(tied), "sorted_u64be_sha256", digest.hexdigest(),
          flush=True)

    def rooted_code(t):
        return "(" + "".join(sorted(rooted_code(c) for c in t)) + ")"

    def edges(t):
        result = []
        def visit(children, v):
            for child in children:
                w = len(result) + 1
                result.append((v, w))
                visit(child, w)
        visit(t, 0)
        return result

    def numerator(t):
        d = n * (n - 1) // 2
        # Every |[q^i]N|, i<=d, is bounded by 2^n times the number
        # of weak compositions of d into n parts. Signed digits are unique.
        bound = (1 << n) * comb(d + n - 1, n - 1)
        bits = (2 * bound).bit_length()
        base = 1 << bits
        mask = (1 << (bits * (d + 1))) - 1

        # Direct proper-coloring DP at q=base modulo base^(d+1).
        # Colors above d cannot contribute through degree d.
        def rows(children):
            row = [1 << (bits * c) for c in range(d + 1)]
            for child in children:
                childrow = rows(child)
                total = sum(childrow) & mask
                row = [(a * (total - b)) & mask for a, b in zip(row, childrow)]
            return row

        y = sum(rows(t)) & mask
        for j in range(1, n + 1):
            y = (y - (y << (bits * j))) & mask
        coeff = []
        for _ in range(d + 1):
            a = y & (base - 1)
            if 2 * a >= base:
                a -= base
            assert abs(a) <= bound
            coeff.append(a)
            y = (y - a) // base
        assert sum(coeff) == factorial(n)
        return tuple(coeff)

    if tied:
        den = prod(1 - (1 << j) for j in range(1, n + 1)) % p
        groups = {}
        for value, desc in classes():
            if value not in tied:
                continue
            if desc[0] == "V":
                t = tuple(shape[i] for i in desc[1])
                code = "V" + rooted_code(t)
            else:
                a, b = shape[desc[1]], shape[desc[2]]
                t = a + (b,)
                code = "E" + "".join(sorted((rooted_code(a), rooted_code(b))))
            num = numerator(t)
            assert sum(a << j for j, a in enumerate(num)) % p == value * den % p
            groups.setdefault((value, num), []).append((code, edges(t)))
        print("distinct_exact_numerators_in_tied_buckets", len(groups))
        for (value, num), witnesses in groups.items():
            if len(witnesses) > 1:
                assert len({code for code, _ in witnesses}) == len(witnesses)
                print("COUNTEREXAMPLE", n, value, witnesses, "N_low_to_high", num)

census(18)
```
