```python
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, lcm, prod
from operator import mul

base = (0, 5, 12, 24, 31, 45, 56)
B = [tuple(b + d for d in (0, 2, 4)) for b in base]
left_J, right_J = list(product(*B[:4])), list(product(*B[4:]))
Js = [u + v for u in left_J for v in right_J]
rows = tuple(range(7))
cols = sorted(set().union(*B))
N = 6 + max(cols)
dmax = (21 + sum(map(max, B))) // 2

splits = [(u, tuple(i for i in rows if i not in u), (-1)**(sum(u) - 6))
          for u in combinations(rows, 4)]

def all_dets(A):
    @lru_cache(None)
    def minor(I, J):
        if not I:
            return 1
        v, prev = J[-1], J[:-1]
        z = 0
        for p, i in enumerate(I):
            term = A[i][v] * minor(I[:p] + I[p+1:], prev)
            z += -term if (p + len(I) - 1) % 2 else term
        return z

    left = [[sgn * minor(u, J) for u, _, sgn in splits] for J in left_J]
    right = [[minor(v, J) for _, v, _ in splits] for J in right_J]
    minor.cache_clear()
    return [sum(map(mul, a, b)) for a in left for b in right]

# Set ab=1, s=(a+b)^2. Paired factors in (8.4) are linear in s.
# Remove one factor a+b for odd n to get g_n(s).
# Multiply odd columns by a+b and divide odd rows by a+b. There
# are three of each, so this does not change any determinant.
def samples_at(s):
    g = [((n+1)//2 if n % 2 else 1) *
         prod(h*(n+1-h)*s + (n+1-2*h)**2 for h in range(1, n//2 + 1))
         for n in range(N+1)]
    return all_dets([{j: g[i+j] * (s if i % 2 == 0 and j % 2 else 1)
                      for j in cols} for i in rows])

samples = [samples_at(s) for s in range(dmax+1)]
f2 = [prod(n+1-h+2*h for h in range(1, n+1)) for n in range(N+1)]
direct2 = all_dets([{j: f2[i+j] for j in cols} for i in rows])

fac = [factorial(i) for i in range(dmax+1)]
def interpolate(values, d):
    a = values[:d+1]
    newton = []
    for i in range(d+1):
        c, rem = divmod(a[0], fac[i])
        assert rem == 0
        newton.append(c)
        a = [y-x for x, y in zip(a, a[1:])]
    h = [newton[-1]]
    for i in reversed(range(d)):
        h = ([newton[i] - i*h[0]] +
             [x-i*y for x, y in zip(h, h[1:])] + [h[-1]])
    return h

# F_J(q) = q^d H_J((1+q)^2/q), hence the midpoint-offset
# coefficient of q^(d-t) in F_J is sum_l h_l binom(2l,l-t).
weights = [[comb(2*l, l-t) for l in range(t, dmax+1)] for t in range(dmax+1)]
den = {j: (j+4)**(j+3) for j in cols}
L = [lcm(*(den[j] for j in group)) for group in B]
pooled = [0]*25
window_signs = [0, 0, 0]  # negative, zero, positive
full_signs = [0, 0, 0]
window_min = window_max = first_negative = None
decreasing_window = decreasing_full = 0

for J, values, at2 in zip(Js, zip(*samples), direct2):
    d = (21 + sum(J)) // 2
    assert 2*d == 21 + sum(J)
    h = interpolate(values, d)
    half = [sum(map(mul, h[t:], weights[t])) for t in range(d+1)]
    full = half[:0:-1] + half
    assert full[0] == prod(factorial(j) for j in J) * prod(y-x for x,y in combinations(J,2))
    assert sum(full) == values[4]
    assert sum(c << k for k,c in enumerate(full)) == at2

    w = prod(l // den[j] for l,j in zip(L,J))
    for t,c in enumerate(half):
        sign = 1 + (c > 0) - (c < 0)
        full_signs[sign] += 1 if t == 0 else 2
        if c < 0 and first_negative is None:
            first_negative = (J, d-t, c)
        if t < 25:
            window_signs[sign] += 1
            pooled[t] += w*c
            cert = (c, J, d-t, t)
            if window_min is None or cert < window_min:
                window_min = cert
            if window_max is None or cert > window_max:
                window_max = cert
    decreasing_window += all(x > y for x,y in zip(half[:24],half[1:25]))
    decreasing_full += all(x > y for x,y in zip(half,half[1:]))

expected = [596828847,831849465,734997936,176375642,295536375,520184891,
            992726244,533795149,705464289,913880480,34814824,135450762,
            823956721,754919384,910281986,419241214,254860552,553369733,
            140987895,677688033,173361712,234416765,191715251,944071746,961516632]
assert [x % 1000000007 for x in pooled] == expected
assert sum(window_signs) == 25*len(Js) and sum(full_signs) == sum(22+sum(J) for J in Js)
print("individual shapes:", len(Js))
print("window counts (negative, zero, positive):", window_signs)
print("full counts (negative, zero, positive):", full_signs)
print("strictly decreasing away from center, window / full:", decreasing_window, decreasing_full)
print("window minimum (coefficient, J, k, t):", window_min)
print("window maximum (coefficient, J, k, t):", window_max)
print("first negative (J, k, coefficient):", first_negative)
print("reassembled weighted pool matches all 25 earlier residues")
```
