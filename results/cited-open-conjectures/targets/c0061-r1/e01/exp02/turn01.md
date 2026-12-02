```python
from collections import Counter, defaultdict
from sympy import Poly, Rational, symbols

t = symbols("t")
zero, one = (Poly(i, t, domain="ZZ") for i in (0, 1))
lam = (5, 3, 1)
mu = (2, 2, 1, 1, 1, 1, 1)

def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for tail in partitions(n - i, i):
            yield (i,) + tail

def dominates(a, b):
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1, max(len(a), len(b)) + 1))

def charge(word):
    total = 0
    while word:
        pos, index = -1, 0
        for letter in range(1, max(word) + 1):
            try:
                pos = word.index(letter, pos + 1)
            except ValueError:
                pos = word.index(letter)
                index += 1
            total += index
            word[pos] = 0
        word = [x for x in word if x]
    return total

def charge_histogram(shape, content):
    rows = [[0] * k for k in shape]
    cells = [(r, c) for r, k in enumerate(shape) for c in range(k)]
    left = [0, *content]
    hist = Counter()

    def fill(i):
        if i == len(cells):
            hist[charge([x for row in rows for x in reversed(row)])] += 1
            return
        r, c = cells[i]
        lower = max(rows[r][c - 1] if c else 1, rows[r - 1][c] + 1 if r else 1)
        for x in range(lower, len(left)):
            if left[x]:
                rows[r][c] = x
                left[x] -= 1
                fill(i + 1)
                left[x] += 1

    fill(0)
    return hist

parts = list(partitions(sum(lam), sum(lam)))
interval = [p for p in parts if dominates(lam, p) and dominates(p, mu)]
assert interval == sorted(interval, reverse=True)
assert interval[0] == lam and interval[-1] == mu

coeff = {}
groups = defaultdict(lambda: zero)
pairs = tableaux = 0
for rho in interval:
    value = one if rho == lam else zero
    for nu in interval[:len(coeff) + 1]:
        if not dominates(nu, rho):
            continue
        hist = charge_histogram(nu, rho)
        pairs += 1
        tableaux += sum(hist.values())
        K = Poly.from_dict({(d,): (-1)**d * n for d, n in hist.items()}, t, domain="ZZ")
        if nu == rho:
            assert K == one
            continue
        term = -coeff[nu] * K
        value += term
        if rho == mu:
            groups[len(nu)] += term
            if nu == lam:
                print("Charge histogram K_lambda,mu(u), degree:count:", sorted(hist.items()))
    coeff[rho] = value

print("Partitions, interval size, comparable pairs, tableaux:", len(parts), len(interval), pairs, tableaux)
print("Final inversion contributions by length of nu (degrees 6 and 7):")
for length, p in sorted(groups.items()):
    print(length, p.nth(6), p.nth(7))
print("Entire Schur coefficient:", coeff[mu].as_expr())
print("Values at t=1/2 and t=1:", coeff[mu].eval(Rational(1, 2)), coeff[mu].eval(1))
```
