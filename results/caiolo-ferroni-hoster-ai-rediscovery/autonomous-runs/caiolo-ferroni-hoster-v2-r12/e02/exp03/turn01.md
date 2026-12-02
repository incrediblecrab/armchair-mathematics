```python
from functools import cache
from itertools import accumulate, product
from math import comb
import sympy as sp

N = 8
bundles = [(0, 0), (1, 0), (2, 1), (3, 1)]
neighborhoods = [(0, 1), (0, 2), (1, 2), (0, 1, 2)]
empty = (0, 0, 0, 0)

def cyclic_corank(h, a, b):
    # Isolated nonhubs can be omitted: each contributes equally to |V| and c.
    edges = [(0, 1)] * a + [(1, 2)] * b
    v = 3
    for count, hubs in zip(h, neighborhoods):
        for _ in range(count):
            edges.extend((v, hub) for hub in hubs)
            v += 1

    def components(skip):
        parent = list(range(v))
        count = v
        for i, (s, t) in enumerate(edges):
            if i == skip:
                continue
            while s != parent[s]:
                s = parent[s]
            while t != parent[t]:
                t = parent[t]
            if s != t:
                parent[s] = t
                count -= 1
        return count

    c = components(-1)
    if any(components(i) != c for i in range(len(edges))):
        return None
    return len(edges) - v + c

@cache
def thinning(h):
    if h == empty:
        return {empty: 1}
    i = next(i for i, count in enumerate(h) if count)
    smaller = list(h)
    smaller[i] -= 1
    prev = thinning(tuple(smaller))
    out = prev.copy()  # Delete this nonhub's whole neighborhood.
    choices = (i,) if i < 3 else range(4)
    for target, m in prev.items():
        for j in choices:
            k = list(target)
            k[j] += 1
            k = tuple(k)
            out[k] = out.get(k, 0) + m
    assert sum(out.values()) == 2**sum(h[:3]) * 5**h[3]
    return out

corank = {}
for h in product(range(N + 1), repeat=4):
    if sum(h) <= N:
        for a, b in product(range(4), range(2)):
            q = cyclic_corank(h, a, b)
            if q is not None:
                corank[h, a, b] = q

# H[S] is the top-column entry for the flat E\S. Its interval depends
# only on the cyclic subsets of S, so all 16 instances share this solve.
H = {}
for key, q in sorted(corank.items(), key=lambda item: item[1]):
    h, a, b = key
    if q == 0:
        assert key == (empty, 0, 0)
        H[key] = (1,)
        continue

    by_corank = [[0] * max(1, u) for u in range(q)]
    for i, j in product(range(a + 1), range(b + 1)):
        bundle_mult = comb(a, i) * comb(b, j)
        for target, m in thinning(h).items():
            child = (target, i, j)
            if child == key or child not in corank:
                continue
            u = corank[child]
            assert u < q
            row = by_corank[u]
            mult = m * bundle_mult
            for k, c in enumerate(H[child]):
                row[k] += mult * c

    # H[S] = (-x)^q - sum_{T proper cyclic subset S} C[S,T] H[T].
    # Difference-array additions multiply by 1+x+...+x^gap.
    diff = [0] * (q + 2)
    for u, row in enumerate(by_corank):
        gap = q - u
        sign = 1 if gap % 2 else -1
        for k, c in enumerate(row):
            diff[k] += sign * c
            diff[k + gap + 1] -= sign * c
    coeff = list(accumulate(diff[:-1]))
    coeff[q] += (-1)**q
    assert coeff.pop() == 0
    assert coeff == coeff[::-1] and min(coeff) > 0
    H[key] = tuple(coeff)

x = sp.Symbol("x")

def sturm_certificate(coeff):
    f = sp.Poly.from_list(list(reversed(coeff)), x, domain=sp.ZZ)
    p = f.exquo(f.gcd(f.diff())).primitive()[1]
    seq = [p, p.diff().primitive()[1]]
    while True:
        divisor = seq[-1]
        # Positive leading coefficient makes prem a positive multiple of rem.
        pos_divisor = divisor if divisor.LC() > 0 else -divisor
        rem = -seq[-2].prem(pos_divisor)
        if rem.is_zero:
            break
        seq.append(rem.primitive()[1])
    assert seq[-1].degree() == 0

    def variations(values):
        signs = [v > 0 for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    return (p.degree(),
            variations((-1)**g.degree() * g.LC() for g in seq),
            variations(g.TC() for g in seq),
            variations(g.LC() for g in seq))

print("n a b | deg(H) deg(P) V(-inf) V(0) V(+inf) | "
      "coefficients [x^0] through [x^floor(deg(H)/2)], remainder by symmetry")
for n in range(5, 9):
    for a, b in bundles:
        key = ((0, 0, 0, n), a, b)
        coeff = H[key]
        assert len(coeff) == corank[key] == 2*n - 2 + a + b
        d = len(coeff) - 1
        print(n, a, b, "|", d, *sturm_certificate(coeff), "|",
              list(coeff[:d//2 + 1]), flush=True)
```
