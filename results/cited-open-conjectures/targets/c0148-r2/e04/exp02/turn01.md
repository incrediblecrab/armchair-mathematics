```python
from collections import Counter
from itertools import product
from math import comb

mu = (12, 10, 8, 6, 4, 2)
lam = (11, 9, 7, 7, 5, 3)
bounds = tuple(sum(mu[:i]) - sum(lam[:i]) for i in range(1, 6))
interval = []
for v in product(*(range(b + 1) for b in bounds)):
    b = (0,) + v + (0,)
    tau = tuple(mu[i] + b[i] - b[i+1] for i in range(6))
    if all(tau[i] >= tau[i+1] for i in range(5)):
        interval.append((sum(v), v, tau))
interval.sort()
assert interval[0][2] == mu and interval[-1][2] == lam

def clean(p):
    return {d: a for d, a in p.items() if a}

def mul(p, r):
    c = Counter()
    for d, a in p.items():
        for e, b in r.items():
            c[d+e] += a*b
    return clean(c)

def exact_div(p, r):
    p = clean(p)
    assert r
    if not p:
        return {}
    low = min(p) - min(r)
    high = max(r)
    quotient = {}
    while p:
        d = max(p) - high
        assert d >= low, ("nonzero remainder", p, r)
        a, rem = divmod(p[d+high], r[high])
        assert rem == 0, ("nonintegral quotient", d, p[d+high], r[high])
        quotient[d] = a
        for e, b in r.items():
            p[d+e] = p.get(d+e, 0) - a*b
            if p[d+e] == 0:
                del p[d+e]
    return quotient

def eigen(tau):
    return Counter(tau[i] - 2*(5-i) for i in range(6))

# In the i-th summand of Delta*D_6, expand prod_{j!=i}(t*x_i-x_j)
# in elementary functions. Inverting vertical Pieri after extracting
# x^(tau+delta) fixes beta and leaves only a five-bit strip to remove.
def branches(tau):
    entries = []
    for i in range(6):
        beta = tuple(x+1 for x in tau[:i]) + tau[i+1:]
        for eps in product((0, 1), repeat=5):
            nu = tuple(x-y for x, y in zip(beta, eps))
            if nu[-1] < 0 or any(nu[j] < nu[j+1] for j in range(4)):
                continue
            l = sum(eps)
            entries.append((nu, 42-sum(nu)-2*(5-l), (-1)**(i+l)))
    return entries

def matrix_entry(entries, rho):
    p = Counter()
    for nu, d, sign in entries:
        if all(rho[j] >= nu[j] >= rho[j+1] for j in range(5)):
            p[d] += sign
    return clean(p)

shift = 2*sum((i+1)*x for i, x in enumerate(mu))
cell = Counter()
for i, row in enumerate(mu):
    for j in range(1, row+1):
        a = row-j
        leg = sum(x >= j for x in mu[i+1:])
        cell[a-2*(leg+1)] += 1
assert cell == {-1: 21, -2: 21}
top = {shift-63+j: comb(21, j) for j in range(22)}
assert min(top) == 161
f = {}
edges = 0
for index, (_, v, tau) in enumerate(interval):
    entries = branches(tau)
    assert matrix_entry(entries, tau) == eigen(tau)
    if tau == mu:
        f[tau] = top
        continue
    numerator = Counter()
    for _, w, rho in interval[:index]:
        if all(a <= b for a, b in zip(w, v)):
            m = matrix_entry(entries, rho)
            if m:
                edges += 1
                numerator.update(mul(m, f[rho]))
    denominator = eigen(mu)
    denominator.subtract(eigen(tau))
    denominator = clean(denominator)
    f[tau] = exact_div(numerator, denominator)
    assert mul(denominator, f[tau]) == clean(numerator)

control = mul(top, {-1: 1, 0: 1, 1: 1})
for i in range(5):
    tau = list(mu)
    tau[i] -= 1
    tau[i+1] += 1
    assert f[tuple(tau)] == control

nonzero = [p for p in f.values() if p]
bad = [(tau, d, a) for tau, p in f.items() for d, a in p.items() if a < 0]
print("bounds / deficit tuples / partitions / nonzero strict matrix entries:",
      bounds, 144, len(f), edges)
print("normalizing exponent / cell exponents:", shift, sorted(cell.items()))
print("nonzero polynomials / nonzero degree coefficients / negative coefficients:",
      len(nonzero), sum(map(len, nonzero)), len(bad))
print("first negative certificates:", bad[:5])
print("gapless / palindromic / both endpoints 1:",
      sum(len(p) == max(p)-min(p)+1 for p in nonzero),
      sum(all(p.get(max(p)+min(p)-d) == a for d, a in p.items()) for p in nonzero),
      sum(p[min(p)] == p[max(p)] == 1 for p in nonzero))
print("support intervals and frequencies:",
      sorted(Counter((min(p), max(p)) for p in nonzero).items()))
p = f[lam]
print("bottom target:", lam, "coefficients by ascending degree:", sorted(p.items()))
print("bottom value at 1:", sum(p.values()))
if p:
    try:
        r = exact_div(p, {j: comb(21, j) for j in range(22)})
    except AssertionError:
        print("bottom not divisible by (1+q)^21")
    else:
        print("bottom divided by (1+q)^21:", sorted(r.items()))
```
