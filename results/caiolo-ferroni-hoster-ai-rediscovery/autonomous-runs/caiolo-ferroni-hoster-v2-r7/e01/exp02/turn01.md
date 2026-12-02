```python
from math import comb
import sympy as S

q = S.symbols("q")
def poly(v):
    return S.Poly(v, q, domain=S.ZZ)

Z, O, Q = map(poly, (0, 1, q))
C = {(0, 0): O}
for n in range(1, 8):
    for j in range(n + 1):
        C[n, j] = C.get((n-1, j-1), Z) + Q**j * C.get((n-1, j), Z)

P = [[O]]
def chow(n, counts):
    h = [Z] * n + [(-1)**n * O]
    for j in range(1, n + 1):
        for k, p in enumerate(P[n-j]):
            v = (-1)**j * counts[j-1] * p
            for i in range(j+1):
                h[k+i] -= v
    assert h[n].is_zero and h[:n] == h[:n][::-1]
    return h[:n]

for n in range(1, 8):
    P.append(chow(n, [C[n,j] for j in range(1,n+1)]))

def subspace(s):
    return chow(7, [C[7,j] - C.get((s,j), Z) for j in range(1,8)])

def pencil(m):
    return chow(7, [C[7,j] - m*C.get((6,j), Z) + (m-O)*C.get((5,j), Z)
                    for j in range(1,8)])

def gamma(h):
    g = []
    for k in range(4):
        g.append(h[k] - sum((comb(6-2*i,k-i)*g[i] for i in range(k)), Z))
    assert all(h[k] == sum((comb(6-2*i,k-i)*g[i] for i in range(4)
                             if 0 <= k-i <= 6-2*i), Z) for k in range(7))
    return g

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def slice_result(name,h,start):
    g = gamma(h)
    D = disc(g)
    roots = D.intervals(eps=S.Rational(1,1000))
    print(name, "deg(D)", D.degree(), "real q isolators (multiplicity)", roots,
          "D sign at", start, "=", S.sign(D.eval(start)), flush=True)
    if name in ("s=6", "m=q-1"):
        print("  sample q =", start, "H ascending =", [v.eval(start) for v in h],
              "gamma ascending =", [v.eval(start) for v in g],
              "discriminant =", D.eval(start), flush=True)

for s in range(1,7):
    slice_result("s="+str(s), subspace(s), 2)
lo, hi = pencil(2*O), pencil(Q-O)
slice_result("m=q-1", hi, 3)

# For 2 <= m <= q-1, the gamma cubic is a convex combination of the
# endpoint cubics. Test the five coefficients of disc(g_lo + t*g_hi).
A, B = gamma(lo), gamma(hi)
values = [disc([a+t*b for a,b in zip(A,B)]) for t in range(5)]
Vinv = S.Matrix([[t**j for j in range(5)] for t in range(5)]).inv()
mixed = []
for k in range(5):
    den = S.ilcm(*(S.denom(w) for w in Vinv.row(k)))
    v = sum((int(den*Vinv[k,i])*values[i] for i in range(5)), Z).exquo_ground(int(den))
    mixed.append(v)
    shifted = v.shift(3)
    print("mixed", k, "degree", v.degree(), "value at q=3", v.eval(3),
          "minimum coefficient after q=3+u", min(shifted.all_coeffs()), flush=True)
    if min(shifted.all_coeffs()) < 0:
        print("  real roots for q>=3:", v.intervals(inf=3, eps=S.Rational(1,1000)), flush=True)
assert mixed[0] == disc(A) and mixed[4] == disc(B)
assert sum((7**k*v for k,v in enumerate(mixed)), Z) == disc([a+7*b for a,b in zip(A,B)])
```
