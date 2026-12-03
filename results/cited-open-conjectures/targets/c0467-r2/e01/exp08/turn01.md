```python
from itertools import product
from math import comb
import sympy as sp

t = sp.symbols("t")
cycles = [(1, 1, 1), (2, 1), (3,)]
signs = [1, -1, 1]
sizes = [1, 3, 2]
irreps = [(1, 1, 1), (1, -1, 1), (2, 0, -1)]

def q_count(k, cyc):
    # At height w, x = v*(1,1,1)-a, sum(a)=(k-w)/2,
    # a_i >= 0 and 0 <= v <= (k-w)/2. Coordinates agree on cycles.
    count = 0
    for w in range(-k, k+1):
        L = k-w
        for z in product(range(-(L//2), L//2+1), repeat=len(cyc)):
            six_v = L + 2*sum(m*x for m, x in zip(cyc, z))
            count += 0 <= six_v <= 3*L and 6*max(z) <= six_v
    return count

def r_count(k, sign):
    return sum(5*abs(y) <= x for x in range(6*k+1)
               for y in (range(-k, k+1) if sign == 1 else [0]))

def numerator(count, period, rank, det):
    # The fixed polytope has dimension rank-1 and denominator dividing
    # period. Its Ehrhart numerator over (1-t**period)**rank has degree
    # strictly less than period*rank, so this is not a truncation test.
    n = [count(k) for k in range(period*rank)]
    h = sum(t**k * sum((-1)**i * comb(rank, i) * n[k-i*period]
                       for i in range(k//period+1)) for k in range(len(n)))
    return sp.Poly(sp.cancel(h*det/(1-t**period)**rank), t, domain=sp.ZZ).as_expr()

q = [numerator(lambda k: q_count(k, cyc), max(cyc), len(cyc)+2,
               (1-t)**2 * sp.prod(1-t**m for m in cyc)) for cyc in cycles]
r = {s: numerator(lambda k: r_count(k, s), 1, 3 if s == 1 else 2,
                  (1-t)**2*(1-s*t)) for s in (1, -1)}
print("Q class numerators:", q)
print("R class numerators:", r)

# In the direct-sum cone for the join, a nonidentity C5 rotation
# forces the five polygon components to be determined by one of
# one-fifth the total polygon height, fixed by the fifth power of s.
f0 = [Q*r[s]**5 for Q, s in zip(q, signs)]
f1 = [Q*r[s].subs(t, t**5) for Q, s in zip(q, signs)]
for d in (4, -1):
    rows = []
    for u in irreps:
        m = sp.Poly(sum(n*v*(x+d*y) for n,v,x,y in zip(sizes,u,f0,f1))/30,
                    t, domain=sp.ZZ)
        rows.append((m.degree(), min(m.nth(i) for i in range(15)),
                     m.eval(1), sum(abs(c) for c in m.all_coeffs())))
    print("C5 Fourier weight", d, "(degree, minimum over 0..14, sum, abs sum):", rows)

mixed = [f.subs(t, 1) for f in f1]
print("Traces at (s, generator):", mixed)
print("Sign multiplicity required on the C5-fixed set:",
      sum(n*s*v for n,s,v in zip(sizes, signs, mixed))/6)
```
