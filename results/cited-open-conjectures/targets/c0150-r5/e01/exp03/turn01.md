```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations
from math import comb

p, q, B = 1_000_000_007, 2, 40
inv = [None] + [pow(1 - pow(q, s, p), -1, p) for s in range(1, 61)]

def run(v, r):
    parts = v
    for _ in range(1, r):
        parts = parts[:-1] + (parts[-1] + v[0],) + v[1:]
    return parts

@cache
def block(k, h, all_retained):
    js = (h,) if all_retained else range(h + 1)
    return sum((-1)**(k - 1 + j) * comb(h, j)
               * pow(inv[1], h - j, p) * inv[k + j] for j in js) % p

def residue(parts, all_retained=False):
    leaves = [0, *accumulate(s - 1 for s in parts)]
    f = [1]
    for i in range(1, len(parts) + 1):
        f.append(sum(f[t] * block(i-t, leaves[i]-leaves[t], all_retained)
                     for t in range(i)) % p)
    return f[-1]

def coefficients(parts):
    # prev[t] counts proper prefix colorings ending in spine color t.
    # Through weight B, colors above B cannot contribute.
    prev = [[0] * (B + 1) for _ in range(B + 1)]
    total = [1] + [0] * B
    for s in parts:
        new = []
        for t, row in enumerate(prev):
            m = B + 1 - t
            r = [total[i] - row[i] for i in range(m)]
            for _ in range(s - 1):
                # Multiply by 1/(1-q) - q^t for one attached leaf.
                g = list(accumulate(r))
                for i in range(t, m):
                    g[i] -= r[i-t]
                r = g
            new.append([0] * t + r)
        prev = new
        total = list(map(sum, zip(*prev)))
    return total

counts, degrees, leading = Counter(), Counter(), Counter()
products = {2: 1, 3: 1}
sector_mismatches, isomorphic, modular_ties, equal_through_B, witnesses = [], [], [], [], []
for a, b in combinations(range(1, 6), 2):
    for c, d in combinations(range(2, 7), 2):
        for v in [(c, d)] + [(c, e, d) for e in range(1, 5)]:
            n = (a + b) * sum(v)
            if not 35 <= n <= 60:
                continue
            key = (a, b, v)
            alpha = run(v, a) + run(v, b)
            rev = v[::-1]
            beta = run(rev, a) + run(rev, b)
            assert sum(alpha) == sum(beta) == n
            if beta in (alpha, alpha[::-1]):
                isomorphic.append(key)
                continue
            L = len(v)
            counts[L] += 1
            if residue(alpha, True) != residue(beta, True):
                sector_mismatches.append(key)
            x, y = residue(alpha), residue(beta)
            products[L] = products[L] * (x-y) % p
            if x == y:
                modular_ties.append(key)
            A, C = coefficients(alpha), coefficients(beta)
            k = next((i for i in range(B + 1) if A[i] != C[i]), None)
            if k is None:
                equal_through_B.append(key)
            else:
                degrees[k] += 1
                if not any(A[:k]) and not any(C[:k]):
                    leading[L] += 1
                witnesses.append((k, n, key, A[k], C[k]))
            if key == (1, 4, (3, 4)):
                assert (A[10], C[10]) == (1, 2)
                print("35-vertex seed: first difference, coefficients, residues:",
                      k, A[10], C[10], x, y)

print("Nonisomorphic pair counts by len(v):", dict(counts), "isomorphic:", isomorphic)
print("All-leaves-retained residue mismatches:", sector_mismatches)
print("Full residue ties:", modular_ties)
print("Product of (alpha residue - beta residue) mod p by len(v):", products)
print("Equal stable coefficients through degree", B, ":", equal_through_B)
print("First differing degree -> count:", sorted(degrees.items()))
print("Distinguished at first weight present in either tree, by len(v):", dict(leading))
print("Latest separations (degree, order, (a,b,v), alpha coefficient, beta coefficient):")
for row in sorted(witnesses, reverse=True)[:5]:
    print(row)
```
