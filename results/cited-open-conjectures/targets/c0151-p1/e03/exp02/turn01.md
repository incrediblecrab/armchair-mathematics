```python
import sympy as S
from itertools import combinations

k, h, z = S.symbols("k h z")
x, u, t = k, k**2, k**3
s = u + t
w = (x, u, t, t, u, 1, s-1)  # cell 5 exceptional, cell 6 ordinary
edges = {(0,1), (1,2), (2,3), (3,4), (0,4)}
edges.update((i,5) for i in range(1,5))
edges.update((i,6) for i in range(5))
A = S.zeros(7)
for i,j in edges:
    A[i,j] = A[j,i] = 1

omega = max(len(C) for r in range(1,8) for C in combinations(range(7),r)
            if all(pair in edges for pair in combinations(C,2)))
n = S.expand(sum(w))
m = S.expand(sum(w[i]*w[j] for i,j in edges))
e = S.expand(sum(w[i]*w[j] for i,j in edges if i == 0))
delta = S.expand(n**2/3 - m)
print("omega, n, m, edges incident to cell 0, Delta:", omega, n, m, e, delta)

# Removing cell 0 leaves a 3-colorable H: {1,3}, {2,4}, {5,6}.
# Interlacing and Ando-Lin: s^-(G) >= s^-(H) >= 2(m-e)/3.
margin_lb = S.expand(4*n**2/9 - (2*m - 2*(m-e)/3))
shifted = S.Poly(margin_lb.subs(k,h+2), h)
assert omega == 3 and all(c > 0 for c in shifted.all_coeffs())
print("uniform lower bound on 4n^2/9 - s^+:", margin_lb)
print("same bound in h=k-2:", shifted.as_expr())

Q = A*S.diag(*w)
samples = list(range(2,101)) + [1000,10000]
previous = None
inertias = set()
monotone = True
for a in samples:
    p = Q.subs(k,a).charpoly(z).as_poly()
    roots = p.intervals(eps=S.Rational(1,10**12))
    assert all(lo > 0 or hi < 0 or lo == hi == 0 for (lo,hi),mult in roots)
    pos = [(lo,hi,mult) for (lo,hi),mult in roots if lo > 0]
    neg = sum(mult for (lo,hi),mult in roots if hi < 0)
    inertias.add((sum(mult for lo,hi,mult in pos), neg, 7-p.degree()+sum(
        mult for (lo,hi),mult in roots if lo == hi == 0)))
    cap = 4*n.subs(k,a)**2/9
    loR = sum(mult*lo**2 for lo,hi,mult in pos)/cap
    hiR = sum(mult*hi**2 for lo,hi,mult in pos)/cap
    assert hiR < 1 and cap*(1-loR) >= margin_lb.subs(k,a)
    if previous is not None:
        monotone &= previous < loR
    previous = hiR
    if a in (2,3,10,99,100,1000,10000):
        print("k, floor(10^12 R) enclosure, floor(10^6 k^2(1-R)) enclosure:",
              a, (S.floor(10**12*loR), S.floor(10**12*hiR)),
              (S.floor(10**6*a*a*(1-hiR)), S.floor(10**6*a*a*(1-loR))))
    if a == 2:
        print("k=2 quotient characteristic polynomial:", S.factor(p.as_expr()))
        print("k=2 positive-root isolators (endpoints in millionths):",
              [(S.floor(10**6*lo), S.ceiling(10**6*hi), mult) for lo,hi,mult in pos])
print("exact root-isolation cases:", len(samples), "quotient inertias:", inertias,
      "strictly increasing R across samples:", bool(monotone))
```
