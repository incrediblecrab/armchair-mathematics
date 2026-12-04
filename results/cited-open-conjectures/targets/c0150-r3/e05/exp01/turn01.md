```python
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb
from operator import mul

# ID 0 is an empty core branch: after completion it is one added leaf.
# A nonempty planted branch has two unordered child slots.
branches = [[0]]
children = [None]
for s in range(1, 11):
    group = []
    for i in range((s - 1) // 2 + 1):
        j = s - 1 - i
        for a in branches[i]:
            for b in branches[j]:
                if a <= b:
                    group.append(len(children))
                    children.append((a, b))
    branches.append(group)

def cores(m):
    # Unique centroid: all three incident core branches have size < m/2.
    for i in range((m - 1) // 3 + 1):
        for j in range(i, (m - 1 - i) // 2 + 1):
            k = m - 1 - i - j
            if 2 * k >= m:
                continue
            for a in branches[i]:
                for b in branches[j]:
                    if a <= b:
                        for c in branches[k]:
                            if b <= c:
                                yield a, b, c
    # Two centroids: join an unordered pair of equally sized planted halves.
    if m % 2 == 0:
        for a, b in combinations_with_replacement(branches[m // 2], 2):
            yield (*children[a], b)

def core_edges(code):
    edges = []
    def visit(parent, branch):
        if branch:
            vertex = len(edges) + 1
            edges.append((parent, vertex))
            for child in children[branch]:
                visit(vertex, child)
    for branch in code:
        visit(0, branch)
    return edges

# Independent count by tree dissymmetry: vertex-rooted + edge-rooted
# minus directed-edge-rooted. r[s] counts planted subcubic cores.
r = [1]
for s in range(1, 20):
    h = s - 1
    r.append((sum(r[i] * r[h-i] for i in range(h+1))
              + (r[h//2] if h % 2 == 0 else 0)) // 2)

def expected(m):
    h = m - 1
    ordered3 = sum(r[i] * r[j] * r[h-i-j]
                   for i in range(h+1) for j in range(h-i+1))
    fixed_swap = sum(r[i] * r[h-2*i] for i in range(h//2+1))
    fixed_cycle = r[h//3] if h % 3 == 0 else 0
    vertex_rooted = (ordered3 + 3*fixed_swap + 2*fixed_cycle) // 6
    ordered_edge = sum(r[i] * r[m-i] for i in range(1, m))
    diagonal = r[m//2] if m % 2 == 0 else 0
    return vertex_rooted - (ordered_edge - diagonal) // 2

def evaluator(inv, reduce):
    # message = L(F) - F(z); inv[k] = L(z^k).
    @cache
    def message(a):
        if a == 0:
            return (inv[1], reduce(-1))
        ab = product(*children[a])
        total = reduce(sum(map(mul, ab, inv[1:])))
        return (total, *(reduce(-x) for x in ab))

    @cache
    def product(a, b):
        A, B = message(a), message(b)
        out = [0] * (len(A) + len(B) - 1)
        for i, x in enumerate(A):
            for j, y in enumerate(B):
                out[i+j] += x*y
        return tuple(map(reduce, out))

    @cache
    def weights(a, b, length):
        ab = product(a, b)
        assert len(ab) + length - 1 < len(inv)
        return tuple(reduce(sum(map(mul, ab, inv[t+1:t+1+len(ab)])))
                     for t in range(length))

    def value(code):
        a, b, c = code
        C = message(c)
        return reduce(sum(map(mul, C, weights(a, b, len(C)))))
    return value

def modular(q, p):
    inv = [0] + [pow(1 - pow(q, k, p), -1, p) for k in range(1, 43)]
    return evaluator(inv, lambda x: x % p)

def exact_numerators(n):
    # Evaluate at q=B modulo B^(d+1), then decode signed base-B digits.
    # Up through d, each coefficient of S is bounded by the unrestricted
    # weak-composition count. Multiplication by D_n costs at most 2^n.
    d = n*(n-1)//2
    bound = (1 << n) * comb(d+n-1, n-1)
    w = (2*bound).bit_length()
    B = 1 << w
    mask = (1 << (w*(d+1))) - 1
    inv = [0] + [sum(1 << (w*j) for j in range(0, d+1, k))
                 for k in range(1, n+1)]
    value = evaluator(inv, lambda x: x & mask)
    D = 1
    for k in range(1, n+1):
        D = (D - (D << (w*k))) & mask

    @cache
    def coefficients(code):
        x = (D * value(code)) & mask
        out = []
        for _ in range(d+1):
            digit = x & (B-1)
            if digit >= B//2:
                digit -= B
            assert abs(digit) <= bound
            out.append(digit)
            x = (x-digit) >> w
        return tuple(out)
    return coefficients

p2 = 167772161
first_value = modular(3, 998244353)
second_value = modular(7, p2)
example_printed = False
totals = [0] * 5
print("m n cores unordered_pairs first_ties second_ties exact_equal "
      "product_squared_second_differences_mod_p2", flush=True)

for m in range(10, 21):
    n = 2*m + 2
    first, ties = {}, {}
    count = 0
    for code in cores(m):
        count += 1
        h = first_value(code)
        if h in first:
            ties.setdefault(h, [first[h]]).append(code)
        else:
            first[h] = code
    assert count == expected(m)
    first_pairs = sum(comb(len(bucket), 2) for bucket in ties.values())
    survivors = []
    certificate = 1
    for h, bucket in ties.items():
        values = [(code, second_value(code)) for code in bucket]
        for (a, x), (b, y) in combinations(values, 2):
            certificate = certificate * (x-y)**2 % p2
            if x == y:
                survivors.append((a, b))
            elif not example_printed:
                print("FIRST-STAGE TIE EXAMPLE:", "m =", m, "first residue =", h,
                      "second residues =", (x, y), "core edge lists =",
                      core_edges(a), core_edges(b), flush=True)
                example_printed = True
    equal = 0
    if survivors:
        coefficients = exact_numerators(n)
        for a, b in survivors:
            A, B = coefficients(a), coefficients(b)
            print("SECOND-STAGE TIE:", n, core_edges(a), core_edges(b), flush=True)
            if A == B:
                equal += 1
                print("EXACT EQUALITY: common D_n*S coefficients, low to high:",
                      A, flush=True)
            else:
                j = next(i for i in range(len(A)) if A[i] != B[i])
                print("EXACT SPLIT: degree and coefficients:", j, A[j], B[j],
                      flush=True)
    row = [count, comb(count, 2), first_pairs, len(survivors), equal]
    totals = [x+y for x, y in zip(totals, row)]
    print(m, n, *row, certificate, flush=True)

print("TOTAL cores, within-order pairs, first ties, second ties, exact equal:",
      *totals)
```
