```python
from collections import Counter, defaultdict
from itertools import permutations
from math import comb
import sympy as sp

R = 40
t = sp.Symbol("t")

# At each u-degree the total x,y,z-degree is fixed, so z=1 loses no
# information. Encode x^a y^b by 64*a+b; all exponents here are below 64.
def product_coeff(A, B, n):
    out = {}
    for i in range(n + 1):
        for a, v in A[i].items():
            for b, w in B[n-i].items():
                k = a + b
                out[k] = out.get(k, 0) + v*w
    return out

X, Y, Z = [{64: 1}], [{1: 1}], [{0: 1}]
for n in range(R + 1):
    x, y, z = (product_coeff(A, B, n) for A, B in ((Y, Z), (X, Z), (X, Y)))
    X.append(x)
    Y.append(y)
    Z.append(z)

YZ = X[1:]  # YZ = (X-x)/u
XX, YYZZ = [], []
for n in range(R + 1):
    XX.append(product_coeff(X, X, n))
    s = Counter(product_coeff(Y, Y, n))
    s.update(product_coeff(Z, Z, n))
    YYZZ.append(s)

# Independent small-case oracle: preorder depth lists encode plane trees
# uniquely. Check label order along edges and between successive siblings.
def brute(p, q, r):
    labels = [1]*p + [2]*q + [3]*r
    orders = [(0,) + u for u in set(permutations(labels))]
    def shapes(ds):
        if len(ds) == len(labels) + 1:
            yield ds
        else:
            for d in range(1, ds[-1] + 2):
                yield from shapes(ds + [d])
    result = Counter()
    for ds in shapes([0]):
        path, last, constraints = [0], {}, []
        degrees = [0]*len(ds)
        for v, d in enumerate(ds[1:], 1):
            del path[d:]
            parent = path[-1]
            constraints.append((parent, v))
            if parent in last:
                constraints.append((last[parent], v))
            last[parent] = v
            degrees[parent] += 1
            path.append(v)
        a = sum(d % 2 == 0 and k % 2 == 0 for d, k in zip(ds, degrees))
        b = sum(d % 2 == 1 and k % 2 == 0 for d, k in zip(ds, degrees))
        result[64*a+b] += sum(all(u[i] <= u[j] for i, j in constraints) for u in orders)
    return +result

def certificate(P):
    H = P.exquo(P.gcd(P.diff())).primitive()[1]
    chain = [H, H.diff()]
    while chain[-1].degree() > 0:
        g = chain[-1]
        # With positive divisor LC, pseudo-remainder is a positive
        # multiple of the rational remainder, preserving the Sturm signs.
        rem = chain[-2].prem(g if g.LC() > 0 else -g)
        assert not rem.is_zero
        chain.append((-rem).primitive()[1])
    pos = [1 if f.LC() > 0 else -1 for f in chain]
    neg = [s * (-1)**f.degree() for s, f in zip(pos, chain)]
    def variations(signs):
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return H.degree(), variations(neg), variations(pos)

stats = defaultdict(Counter)
first_failure = {}
for r in range(2, R + 1):
    A = product_coeff(YZ, XX, r)
    B = product_coeff(YZ, YYZZ, r)
    forests = 4 * comb(2*r + 4, r) // (2*r + 4)
    for prefix, w in [((1, 2), 3), ((2, 1), 4)]:
        F = Counter(B)
        F.update({k: w*v for k, v in A.items()})
        assert sum(F.values()) == (w + 2)*forests
        if r == 2:
            assert F == brute(*prefix, r)
        rows = defaultdict(Counter)
        for k, v in F.items():
            a, b = divmod(k, 64)
            rows[a//2][b//2] += v
        s = stats[prefix]
        s["compositions"] += 1
        for i, row in sorted(rows.items()):
            coeffs = [row[j] for j in range(max(row) + 1)]
            d = len(coeffs) - 1
            s["nonzero_rows"] += 1
            if not d:
                s["constants"] += 1
                continue
            P = sp.Poly.from_list(coeffs[::-1], gens=t, domain=sp.ZZ)
            h, vm, vp = certificate(P)
            real = vm - vp
            assert 0 <= real <= h
            s["Sturm_tests"] += 1
            s["max_degree"] = max(s["max_degree"], d)
            s["sum_squarefree_degrees"] += h
            s["sum_distinct_real_counts"] += real
            s["rows_with_repetitions"] += int(d != h)
            s["rows_with_zero_root"] += int(coeffs[0] == 0)
            s["failures"] += int(real < h)
            if real < h and prefix not in first_failure:
                first_failure[prefix] = (prefix + (r,), i, coeffs, h, vm, vp)
            if (r == 2 and i == 0) or (r == R and d == 4):
                print("sample (M, i, coefficients ascending, deg H, V-, V+):",
                      prefix + (r,), i, coeffs, h, vm, vp)
        if r == R:
            print("r=40 (prefix, row indices, max degree):",
                  prefix, sorted(rows), max(max(row) for row in rows.values()))
for prefix, s in stats.items():
    print(prefix, dict(s))
print("first failure per family (M, i, coefficients ascending, deg H, V-, V+):",
      first_failure)
```
