```python
from math import comb, prod
from fractions import Fraction as F
import sympy as sp

# Each flag count is a vector in the basis binom(m,j), 0 <= j <= 6.
flags = []
for mask in range(64):
    ranks = [i for i in range(1, 7) if mask & (1 << (i-1))]
    a = [0]*7
    a[mask.bit_length()] = prod(comb(b, c) for c, b in zip(ranks, ranks[1:]))
    flags.append(a)

delta = [[flags[R ^ 32][j] - flags[R][j] if R & 32 else 0
          for j in range(7)] for R in range(64)]

def beta(f, T):
    return [sum((-1)**((T ^ R).bit_count()) * f[R][j]
                for R in range(64) if (R & T) == R) for j in range(7)]

A = [[0]*4 for _ in range(7)]
for T in range(32, 64):
    b = beta(flags, T)
    assert beta(delta, T) == [-x for x in b]
    S = 63 ^ T
    if not (S & (S << 1)):
        for j in range(7):
            A[j][S.bit_count()] += b[j]
print("Single-block correction = -G_h: all 32 coatom-containing beta rows verified symbolically.")
print("G_m binomial-basis rows j=0..6 (ascending gamma powers):", A)

def G(m):
    return [sum(comb(m,j)*A[j][k] for j in range(7)) for k in range(4)]

# Independent uniform H* from Prop. 6.9; seven values certify degree <= 6.
x, m = sp.symbols("x m")
E = [sp.Integer(1)]
for j in range(1, 6):
    E.append(sp.expand((1+(j-1)*x)*E[-1] + x*(1-x)*sp.diff(E[-1], x)))
for n in range(7, 14):
    H = comb(n-1,6) + sum(comb(n,j)*comb(n-j-1,6-j)*E[j]*
                            sum(x**i for i in range(1,7-j)) for j in range(6))
    assert sp.expand(H-sum(c*x**k*(1+x)**(6-2*k) for k,c in enumerate(G(n)))) == 0
print("Independent uniform H* identity verified; G_7 =", G(7))

# Q_m = m D_m / C_m = sum_{j<6} (j-6) A_j binom(m,j).
# B[k] is the coefficient vector multiplying binom(m-8,k) in Q_m.
B = [[sum((j-6)*comb(8,j-k)*A[j][i] for j in range(k,6))
      for i in range(4)] for k in range(6)]
print("Q_m shifted Newton rows k=0..5:", B)
for n in range(8,15):
    assert [comb(n,6)*sum(comb(n-8,k)*B[k][i] for k in range(6)) for i in range(4)] == [
        n*(comb(n-1,6)*a-comb(n,6)*b) for a,b in zip(G(n),G(n-1))]

def ev(c,t):
    return sum(a*t**i for i,a in enumerate(c))
def cert(t,sign):
    return sign*ev(G(7),t)>0 and all(sign*ev(c,t)>0 for c in B)

for t in [F(-1), F(-1,5), F(-1,10)]:
    print("cut", t, "G_7 =", str(ev(G(7),t)), "Q Newton signs =",
          [int(v>0)-int(v<0) for v in (ev(c,t) for c in B)])

cuts = sorted({F(-p,q) for p in range(1,31) for q in range(1,41)},
              key=lambda t:(abs(t.numerator)+t.denominator,t.denominator))
u = next((t for t in [F(-1)]+cuts if cert(t,1) and
          any(s>t and cert(s,-1) for s in cuts)),None)
v = next((t for t in [F(-1,10)]+cuts if u is not None and t>u and cert(t,-1)),None)
print("certified cut pair:", u,v)

if v is not None:
    for label, fn in [
        ("constant", lambda c:c[0]), ("u", lambda c:ev(c,u)),
        ("-v evaluation", lambda c:-ev(c,v)), ("leading", lambda c:c[3])]:
        vals = [F(fn(c)) for c in [G(7)]+B]
        scale = sp.ilcm(*(a.denominator for a in vals))
        print(label,"scale",scale,"base then six Newton entries",[int(scale*a) for a in vals])
        poly = sp.Poly(sum(int(scale*F(fn(c)))*sp.prod(m-8-i for i in range(k))/
                           sp.factorial(k) for k,c in enumerate(B)), m)
        print("  Q factorization:", sp.factor(poly.as_expr()),
              "; exact roots in [8,infinity):",poly.count_roots(8,sp.oo))
```
