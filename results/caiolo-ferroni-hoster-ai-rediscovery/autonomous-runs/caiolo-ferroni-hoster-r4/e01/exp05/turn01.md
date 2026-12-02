```python
from math import comb, factorial
import sympy as sp

def gamma_rows(q):
    # G[i][a] counts a-dimensional subspaces of an i-dimensional space.
    G = [[1]]
    for i in range(1, 8):
        G.append([1] + [G[i-1][a-1] + q**a * G[i-1][a]
                         for a in range(1, i)] + [1])

    # Prop. 4.6: F[top] = -sum_{v<top} (-1)^d (1+...+x^d) F[v].
    F = {(0, 0): [1]}
    for r in range(1, 7):
        for i in range(r+1):
            j = r-i
            f = [0]*(r+1)
            for a in range(i+1):
                for b in range(j+1):
                    d = r-a-b
                    if not d:
                        continue
                    w = -(-1)**d * G[i][a] * comb(j, b)
                    for e, v in enumerate(F[a, b]):
                        for k in range(d+1):
                            f[e+k] += w*v
            F[i, j] = f

    # Prop. 4.7 includes F[top] once. Substituting it from Prop. 4.6
    # cancels the last x^d term, leaving 1+...+x^(d-1).
    # B[b] is the coefficient of binom(n,b) in H*, in the x basis.
    B = [[0]*7 for _ in range(7)]
    for (a, b), f in F.items():
        d = 7-a-b
        w = -(-1)**d * G[7][a]
        for e, v in enumerate(f):
            for k in range(d):
                B[b][e+k] += w*v
    out = []
    for h in B:
        residual = h[:]
        g = []
        for k in range(4):
            g.append(residual[k])
            for t in range(7-2*k):
                residual[k+t] -= g[k]*comb(6-2*k, t)
        assert not any(residual)
        out.append(g)
    return out

def gamma(rows, n):
    return tuple(sum(comb(n, b)*rows[b][k] for b in range(7)) for k in range(4))

def disc(g):
    a, b, c, d = g  # ascending powers
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def chow(g):
    return tuple(sum(g[k]*comb(6-2*k, i-k) for k in range(4)
                     if 0 <= i-k <= 6-2*k) for i in range(7))

# Convert values at 0,...,d into ordinary ascending power coefficients.
# All input polynomials to this function have integral power coefficients.
def power_coeff(values):
    diff = list(values)
    coeff = [0]*len(diff)
    basis = [1]
    for k in range(len(diff)):
        s, rem = divmod(diff[0], factorial(k))
        assert not rem
        for i, v in enumerate(basis):
            coeff[i] += s*v
        basis = [v-k*w for v, w in zip([0]+basis, basis+[0])]
        diff = [b-a for a, b in zip(diff, diff[1:])]
    return coeff

def ev(p, x):
    s = 0
    for v in reversed(p):
        s = s*x + v
    return s

# D(Q,N) = 720^4 disc(gamma(q=2+Q, n=6+N)).
# 720 clears the denominators of binom(n,b) for b<=6.
# Each gamma coefficient has q-degree <=21: each flag count uses a
# partial subspace flag in dimension 7, of degree <= binom(7,2).
# The discriminant is quartic, hence the bidegree bound (84,24).
scale = factorial(6)**4
def slice_coeff(q):
    rows = gamma_rows(q)
    return power_coeff([scale*disc(gamma(rows, n)) for n in range(6, 31)])

slices = [slice_coeff(q) for q in range(2, 87)]
C = [power_coeff(col) for col in zip(*slices)]  # C[j][i] multiplies N^j Q^i
for q, n in [(2, 8), (17, 4913), (97, 41), (257, 257**3)]:
    rows = gamma_rows(q)
    g = gamma(rows, n)
    assert ev([ev(col, q-2) for col in C], n-6) == scale*disc(g)
    if q == 2:
        print("q,n =", (q,n), "gamma =", g, "H* ascending =", chow(g),
              "discriminant =", disc(g))

neg = [(i,j) for j,col in enumerate(C) for i,v in enumerate(col) if v < 0]
pos = [(i,j) for j,col in enumerate(C) for i,v in enumerate(col) if v > 0]
print("D in Q=q-2,N=n-6: positive, negative, zero coefficient counts =",
      len(pos), len(neg), 85*25-len(pos)-len(neg))
print("D(0,0) =", C[0][0], "negative coefficient positions (first 25) =", neg[:25])
print("actual degrees (Q,N) =", tuple(max(z[k] for z in pos+neg) for k in (0,1)))
if not neg and C[0][0] > 0:
    print("Exact positivity certificate on the ENTIRE quadrant; no negative intervals.")
else:
    N = sp.Symbol("N")
    for q in [2,3,4,5,7,8,9,11,16,23,32,49,64,97,128,256,1024,65536]:
        p = [ev(col, q-2) for col in C]
        if min(p) >= 0 and p[0] > 0:
            print("q =", q, "no nonnegative N roots (coefficient signs)")
            continue
        P = sp.Poly.from_list(p[::-1], N, domain=sp.ZZ).primitive()[1]
        boxes = P.intervals(inf=0, eps=sp.Rational(1,8))
        print("q =", q, "root boxes in N=n-6 =", boxes, "sign at N=0 =", sp.sign(p[0]))
        probes = {0, max(0, q**3-6)}
        for (lo, hi), mult in boxes:
            probes.update(range(max(0,int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
        bad = next((t for t in sorted(probes) if ev(p,t)<0), None)
        if bad is not None:
            n = bad+6
            g = gamma(gamma_rows(q), n)
            print("COUNTEREXAMPLE q,n =", (q,n), "gamma =", g,
                  "H* ascending =", chow(g), "discriminant =", disc(g))
            break
```
