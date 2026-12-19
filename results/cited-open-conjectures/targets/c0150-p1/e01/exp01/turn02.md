```python
from functools import cache
from hashlib import sha256
from math import comb, factorial, prod
from operator import mul

def census(n):
    p = (1 << 61) - 1
    u = [0] + [pow(1 - (1 << k), -1, p) for k in range(1, n + 1)]
    size, children, factor, kernel = [], [], [], []
    end = [0]

    def forests(weight, last):
        if weight == 0:
            yield ()
            return
        stop = min(last + 1, end[min(weight, len(end) - 1)])
        for i in range(stop):
            for prefix in forests(weight - size[i], i):
                yield prefix + (i,)

    @cache
    def conditional(ch):
        if not ch:
            return (1,)  # Coefficients start at z^1.
        a, b = conditional(ch[:-1]), factor[ch[-1]]
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i + j] += x * y
        return tuple(x % p for x in out)

    for s in range(1, n // 2 + 1):
        for ch in forests(s - 1, end[-1] - 1):
            f = conditional(ch)
            assert len(f) == s
            total = sum(map(mul, f, u[1:])) % p
            b = (total,) + tuple(-x for x in f)
            size.append(s)
            children.append(ch)
            factor.append(b)
            kernel.append(tuple(sum(map(mul, b, u[k:k+s+1])) % p
                                for k in range(1, n - s + 1)))
        end.append(len(size))
    assert [b-a for a, b in zip(end, end[1:])] == [1,1,2,4,9,20,48,115,286,719][:n//2]

    def attach(f, i):
        return sum(map(mul, f, kernel[i])) % p

    def classes():
        for ch in forests(n - 1, end[(n - 1) // 2] - 1):
            yield attach(conditional(ch[:-1]), ch[-1]), "V", ch
        if n % 2 == 0:
            for i in range(end[-2], end[-1]):
                f = conditional(children[i])
                for j in range(i, end[-1]):
                    yield attach(f, j), "E", (i, j)

    star = sum((-1)**j * comb(n-1, j) * u[j+1] * pow(u[1], n-1-j, p)
               for j in range(n)) % p
    assert attach(conditional((0,) * (n-2)), 0) == star

    seen, tied = set(), set()
    counts = {"V": 0, "E": 0}
    for h, kind, ch in classes():
        counts[kind] += 1
        if h in seen:
            tied.add(h)
        seen.add(h)
    assert sum(counts.values()) == {18: 123867, 19: 317955, 20: 823065}[n]
    digest = sha256()
    for h in sorted(seen):
        digest.update(h.to_bytes(8, "big"))
    print("order", n, "centroid_counts", counts, "distinct_residues", len(seen),
          "tied_buckets", len(tied), "sorted_u64be_sha256", digest.hexdigest(), flush=True)
    if not tied:
        return

    @cache
    def tree(i):
        return tuple(tree(j) for j in children[i])

    def code(t):
        return "(" + "".join(sorted(code(c) for c in t)) + ")"

    def edges(t):
        out = []
        def visit(t, v):
            for c in t:
                w = len(out) + 1
                out.append((v, w))
                visit(c, w)
        visit(t, 0)
        return out

    def numerator(t):
        d = comb(n, 2)
        bound = (1 << n) * comb(d+n-1, n-1)
        bits = (2 * bound).bit_length()
        base = 1 << bits
        mask = (1 << (bits * (d+1))) - 1

        # Direct proper-coloring sum through degree d, packed in base 2^bits.
        def rows(t):
            row = [1 << (bits*c) for c in range(d+1)]
            for child in t:
                r = rows(child)
                total = sum(r) & mask
                row = [(a * (total-b)) & mask for a, b in zip(row, r)]
            return row

        y = sum(rows(t)) & mask
        for j in range(1, n+1):
            y = (y - (y << (bits*j))) & mask
        out = []
        for _ in range(d+1):
            a = y & (base-1)
            if 2*a >= base:
                a -= base
            assert abs(a) <= bound
            out.append(a)
            y = (y-a) // base
        assert sum(out) == factorial(n)
        return tuple(out)

    den = prod(1 - (1 << j) for j in range(1, n+1)) % p
    groups = {}
    for h, kind, ch in classes():
        if h not in tied:
            continue
        if kind == "V":
            t = tuple(tree(i) for i in ch)
            canon = "V" + code(t)
        else:
            a, b = map(tree, ch)
            t = a + (b,)
            canon = "E" + "".join(sorted((code(a), code(b))))
        num = numerator(t)
        assert sum(a << j for j, a in enumerate(num)) % p == h * den % p
        groups.setdefault((h, num), []).append((canon, edges(t)))
    print("trees_in_tied_buckets", sum(map(len, groups.values())),
          "distinct_exact_numerators_in_tied_buckets", len(groups))
    for (h, num), witnesses in groups.items():
        if len(witnesses) > 1:
            assert len({c for c, _ in witnesses}) == len(witnesses)
            print("COUNTEREXAMPLE", n, h, witnesses, "N_low_to_high", num)

census(19)
```
