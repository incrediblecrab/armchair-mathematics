```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations, product
from math import comb

P, Q = 1_000_000_007, 2

def words(n):
    return map("".join, product("01", repeat=n))

def W(u, v):
    return u + "".join(bit + u for bit in v)

def deck(w):
    return Counter((j-i, w.count("1", i, j))
                   for j in range(1, len(w)+1) for i in range(j))

def canon(s):
    return min(s, s[::-1])

pairs, raw = {}, Counter()
for m, k in product((2, 3), (2, 3, 4)):
    for u, v in product(words(m), words(k)):
        x, y = W(u, v), W(u, v[::-1])
        if canon(x) == canon(y):
            continue
        assert deck(x) == deck(y)
        for a, b in combinations((1, 2, 3), 2):
            s, t = (tuple(a if bit == "0" else b for bit in w) for w in (x, y))
            key = tuple(sorted((canon(s), canon(t))))
            pairs.setdefault(key, (u, v, a, b, s, t))
            raw[m, k] += 1

@cache
def Lmon(j):
    return pow(1 - pow(Q, j, P), -1, P)

h = Lmon(1)

@cache
def binomial_factor(ell):
    return tuple((-1)**j * comb(ell, j) * pow(h, ell-j, P) % P
                 for j in range(ell+1))

def screen(s):
    f, total = [0], 1
    for ell in s:
        incoming = [total] + [-v for v in f[1:]]
        f = [0] * (len(incoming) + ell + 1)
        for j, c in enumerate(binomial_factor(ell), 1):
            for i, v in enumerate(incoming):
                f[i+j] += c*v
        f = [v % P for v in f]
        total = sum(v*Lmon(j) for j, v in enumerate(f[1:], 1)) % P
    return total

# Independent spine-edge inclusion-exclusion, grouped by the number of
# nonempty runs of selected edges. A block forces one common spine color.
@cache
def block(k, ell):
    return (-1)**(k-1) * sum(c*Lmon(k+j)
                              for j, c in enumerate(binomial_factor(ell))) % P

def by_runs(s):
    rows = [[1]]
    for end in range(1, len(s)+1):
        row, ell = [0]*(end//2+1), 0
        for start in range(end-1, -1, -1):
            ell += s[start]
            k = end-start
            factor = block(k, ell)
            for r, v in enumerate(rows[start]):
                row[r + (k > 1)] += factor*v
        rows.append([v % P for v in row])
    return rows[-1]

# Count proper colorings over the integers through weight D. No color > D
# can contribute. Each leaf at a spine vertex of color c multiplies its
# row by (1-q)^(-1) - q^c, implemented by a prefix sum minus a shift.
def coefficients(s, D):
    old, total = None, [1] + [0]*D
    for ell in s:
        new = []
        for c in range(D+1):
            row = total[:D-c+1]
            if old is not None:
                row = [x-y for x, y in zip(row, old[c])]
            for _ in range(ell):
                row = [v - (row[i-c] if i >= c else 0)
                       for i, v in enumerate(accumulate(row))]
            new.append([0]*c + row)
        old, total = new, list(map(sum, zip(*new)))
    return total

print("Nonisomorphic parameter tuples by (|u|,|v|):", sorted(raw.items()))
print("Distinct unordered tree pairs:", len(pairs))
orders, run_hist, lag_hist = [], Counter(), Counter()
witnesses, modular_ties, prefix_ties = [], [], []
certificate_product = 1
for key, (u, v, a, b, s, t) in pairs.items():
    par = (u, v, a, b)
    n = len(s) + sum(s)
    orders.append(n)
    x, y = screen(s), screen(t)
    certificate_product = certificate_product * (x-y)**2 % P
    if x == y:
        modular_ties.append(par)
    g, j = by_runs(s), by_runs(t)
    assert sum(g) % P == x and sum(j) % P == y and g[:2] == j[:2]
    r = next((i for i in range(len(g)) if g[i] != j[i]), None)
    run_hist[r] += 1

    for D in (2*len(s)+8, 4*len(s)+16):
        A, B = coefficients(s, D), coefficients(t, D)
        d = next((i for i in range(D+1) if A[i] != B[i]), None)
        if d is not None:
            low = next(i for i in range(d+1) if A[i] or B[i])
            lag_hist[d-low] += 1
            witnesses.append((d-low, d, par, n, A[d], B[d]))
            break
    else:
        prefix_ties.append((par, D))
    if par == ("01", "01", 1, 2):
        print("Seed: words, n, residues, [q^9], run differences mod p:",
              W(u,v), W(u,v[::-1]), n, (x,y), (A[9],B[9]),
              [(v-w) % P for v,w in zip(g,j)])

print("Tree order range:", min(orders), max(orders))
print("Product of squared residue differences over distinct pairs mod p:",
      certificate_product)
print("Modular ties:", modular_ties)
print("First differing run count (modular):", dict(run_hist))
print("Pairs with an integer coefficient witness:", len(witnesses))
print("First difference minus first supported degree:", sorted(lag_hist.items()))
if witnesses:
    print("Largest lag witness (lag, degree, parameters, n, coefficients):",
          max(witnesses))
    print("Largest first-difference degree witness:",
          max(witnesses, key=lambda x: x[1]))
print("Unresolved integer prefixes:", prefix_ties)
```
