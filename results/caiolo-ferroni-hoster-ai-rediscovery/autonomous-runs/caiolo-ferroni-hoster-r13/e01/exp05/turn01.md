```python
from functools import cache
from math import comb
import sympy as s

q = s.symbols("q")
def P(a):
    return s.Poly(a, q, domain=s.ZZ)

zero, one, t = P(0), P(1), P(q)

@cache
def gaussian(n, k, e):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k, e) + t**(e*(n-k))*gaussian(n-1, k-1, e)

@cache
def upper(i, j):
    k = j-i
    aa = gaussian(7-i, k, 2)
    return gaussian(6-i, k, 1), aa-gaussian(6-i, k, 2), aa

# Flag f-vector, then Boolean-lattice inversion to the flag h-vector.
beta = []
for mask in range(64):
    I, A, i = one, zero, 0
    for j in [r for r in range(1, 7) if mask & (1 << (r-1))] + [7]:
        ii, ia, aa = upper(i, j)
        I, A, i = I*ii, I*ia + A*aa, j
    beta.append(A)
for b in range(6):
    for m in range(64):
        if m & (1 << b):
            beta[m] -= beta[m ^ (1 << b)]

# Theorem 4.9: H*(x) = (1+x)^6 G(x/(1+x)^2).
g = [zero]*4
for m in range(32):
    if not (m & (m << 1)):
        g[m.bit_count()] += beta[63 ^ m]
d, c, b, a = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
assert not a.is_zero and not D.is_zero
for k, p in enumerate(g):
    print("gamma", k, "=", p.as_expr().factor())

# Independent symbolic check from Definitions 2.4, 2.8 and 3.1.
# Z acts on vectors constant on rank/type by summing over upper flats.
states = [(0, 0)] + [(r, h) for r in range(1, 7) for h in (0, 1)] + [(7, 1)]
n = len(states)
Z = [[zero for _ in states] for _ in states]
for u, (i, h) in enumerate(states):
    Z[u][u] = one
    for v, (j, l) in enumerate(states):
        if i < j:
            ii, ia, aa = upper(i, j)
            Z[u][v] = ((ii, ia), (zero, aa))[h][l]
mu = [[zero for _ in states] for _ in states]
for u in reversed(range(n)):
    mu[u][u] = one
    for v in range(u+1, n):
        mu[u][v] = -sum((Z[u][w]*mu[w][v] for w in range(u+1, v+1)), zero)
for x in (0, -1, 2, -2, 3, -3, 4):
    H = [zero]*n
    H[-1] = one
    for u in reversed(range(n-1)):
        i = states[u][0]
        for v in range(u+1, n):
            j = states[v][0]
            rev = sum((mu[u][w]*Z[w][v]*x**(states[w][0]-i)
                       for w in range(u, v+1)), zero)
            H[u] += (-1)**(j-i)*rev.exquo(P(x-1))*H[v]
    assert H[0] == sum((p*x**k*(1+x)**(6-2*k) for k, p in enumerate(g)), zero)
print("Definition-level identity verified in Z[q] at seven distinct x (degree <= 6).")

shift = D.shift(2).all_coeffs()
print("discriminant: degree, lowest exponent, leading coefficient:",
      D.degree(), D.terms()[-1][0][0], D.LC())
print("D(q+2) coefficient signs (+,0,-):",
      tuple(sum(1 for v in shift if s.sign(v) == h) for h in (1, 0, -1)))

roots = D.intervals(eps=s.Rational(1, 1024))
print("All real discriminant roots, in order (rational isolator, multiplicity):", roots)
sgn = s.sign(D.LC())
witnesses = set()
for i in reversed(range(len(roots)+1)):
    left = roots[i-1][0] if i else None
    right = roots[i][0] if i < len(roots) else None
    if sgn < 0:
        print("Negative gap:", "root "+str(i) if left else "-infinity",
              "to", "root "+str(i+1) if right else "+infinity")
        if right is None:
            v = int(s.nextprime(max(1, s.ceiling(left[1]) if left else 1)))
            assert D.eval(v) < 0
            witnesses.add(v)
            print("  Unbounded gap contains all sufficiently large prime powers; witness:", v)
        else:
            lo = max(2, int(s.floor(left[0]))+1 if left else 2)
            hi = int(s.floor(right[1]))
            hits = [v for v in range(lo, hi+1)
                    if len(s.factorint(v)) == 1 and D.eval(v) < 0]
            witnesses.update(hits)
            print("  Prime powers:", hits)
    if left:
        sgn *= (-1)**roots[i-1][1]

for v in sorted(witnesses | {2}):
    gm = [int(p.eval(v)) for p in g]
    H = [sum(gm[k]*comb(6-2*k, j-k) for k in range(4) if 0 <= j-k <= 6-2*k)
         for j in range(7)]
    print("q =", v, "G ascending =", gm, "H* ascending =", H, "disc(G) =", D.eval(v))
```
