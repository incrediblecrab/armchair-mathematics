```python
from math import comb
from fractions import Fraction
import sympy as sp
from sympy.polys.rings import ring

R, u, v = ring("u,v", sp.ZZ)
one, zero = R.one, R.zero
t = sp.Symbol("t")

def gaussian(n, z):
    rows = [[one]]
    for i in range(1, n + 1):
        p = rows[-1]
        rows.append([one] + [p[a-1] + z**a*p[a] for a in range(1, i)] + [one])
    return rows

A, B = gaussian(7, u), gaussian(2, v)
h = {}
for i in range(8):
    for j in range(3):
        p = [one] + [zero]*max(0, i+j-1)
        for a in range(i+1):
            for c in range(j+1):
                d = i+j-a-c
                if d < 2:
                    continue
                w = A[i][a]*B[j][c]
                for k, f in enumerate(h[a,c]):
                    wf = w*f
                    for ell in range(1, d):
                        p[k+ell] = p[k+ell] + wf
        h[i,j] = p

def gamma(b):
    n = b+1
    p = h[b,2].copy()
    g = []
    for k in range(n//2+1):
        g.append(p[k])
        for ell in range(n-2*k+1):
            p[k+ell] = p[k+ell] - comb(n-2*k, ell)*g[k]
    assert not any(p) and g[0] == one
    return g

def discriminant(g):
    # C(y) is monic, with coefficient list g in descending order.
    if len(g) == 4:
        _, a, b, c = g
        return a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c
    _, a, b, c, d = g
    I = b*b - 3*a*c + 12*d
    J = 72*b*d + 9*a*b*c - 27*c*c - 27*a*a*d - 2*b**3
    return (4*I**3 - J**2).exquo(R(27))

def shifted_certificate(D):
    # Coefficients of (2+U)^du(2+V)^dv D(1/(2+U),1/(2+V)).
    # The nonnegative orthant covers q>=2 and m>=3.
    du = max(i for i,j in D)
    dv = max(j for i,j in D)
    table = [[0]*(dv+1) for _ in range(du+1)]
    for (i,j), c in D.items():
        a, b = du-i, dv-j
        row = [int(c)*comb(b,k)*2**(b-k) for k in range(b+1)]
        for l in range(a+1):
            f = comb(a,l)*2**(a-l)
            for k, z in enumerate(row):
                table[l][k] += f*z
    entries = [z for r in table for z in r]
    print("shifted discriminant: bidegree bound, positive/zero/negative counts, constant:",
          (du,dv), tuple(sum(sp.sign(z)==s for z in entries) for s in (1,0,-1)),
          table[0][0])
    return min(entries) >= 0 and table[0][0] > 0

def specialize(g, q, m):
    du = max(i for f in g for i,j in f)
    dv = max(j for f in g for i,j in f)
    Q = [q**i for i in range(du+1)]
    S = [(m-1)**j for j in range(dv+1)]
    z = [sum(int(c)*Q[du-i]*S[dv-j] for (i,j),c in f.items()) for f in g]
    return sp.Poly.from_list(z[::-1], t, domain=sp.QQ).monic()

def sturm(P):
    S = P.sqf_part()
    chain = S.sturm()
    left = [int(sp.sign(f.LC()))*(-1)**f.degree() for f in chain]
    right = [int(sp.sign(f.eval(0))) for f in chain]
    def variations(s):
        s = [z for z in s if z]
        return sum(a != b for a,b in zip(s,s[1:]))
    return S.degree(), variations(left)-variations(right), left, right

for b in (7,5):
    print("\nb =", b, flush=True)
    g = gamma(b)
    print("lowest u term of each gamma coefficient (power, coefficient in v):")
    for f in g:
        k = min(i for i,j in f)
        print(k, sum(int(c)*sp.Symbol("v")**j for (i,j),c in f.items() if i==k))
    P = specialize(g, 2, 3)
    print("(q,m)=(2,3), normalized G =", (P/P.eval(0)).expand())
    print("squarefree degree, negative count, signs at -infinity and 0:", sturm(P))
    D = discriminant(g)
    passed = shifted_certificate(D)
    print("discriminant strictly positive on entire parameter domain:", passed, flush=True)
    if not passed:
        qs = [2,3,4,5,7,8,9,11,16,25,49,64,125,256,1024,2**20,2**40]
        ms = [3,4,5,6,9,17,65,257,1025,2**20+1,2**40+1]
        counts = {}
        for q in qs:
            for m in ms:
                P = specialize(g,q,m)
                deg, roots, left, right = sturm(P)
                counts[deg,roots] = counts.get((deg,roots),0)+1
                if roots < deg:
                    print("COUNTEREXAMPLE:", (b,q,m), "G =", (P/P.eval(0)).expand(),
                          "Sturm:", deg, roots, left, right)
                    raise SystemExit
        print("finite grid (squarefree degree, negative count):", counts)
```
