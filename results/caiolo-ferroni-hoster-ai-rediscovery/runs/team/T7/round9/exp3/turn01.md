```python
from collections import Counter
from fractions import Fraction
from itertools import accumulate, product
from math import comb
import sympy as sp

def gaussian(n, q):
    rows = [[1]]
    for i in range(1, n + 1):
        p = rows[-1]
        rows.append([1] + [p[k-1] + q**k*p[k] for k in range(1, i)] + [1])
    return rows

def from_roots(roots):
    p = [1]
    for v in roots:
        p = [u - v*w for u, w in zip([0] + p, p + [0])]
    return p

def zero(v):
    return v.is_zero if isinstance(v, sp.Poly) else v == 0

def chow(a, b, q, s):
    Q, S = gaussian(a, q), gaussian(b, s)
    states = sorted((i+j-h, h, i, j)
                    for h in (0, 1)
                    for i in range(h, a+h) for j in range(h, b+h)
                    if (h, i, j) != (1, 1, 1))
    F = {}
    R = a+b-1
    for state in states:
        r, h, I, J = state
        if not r:
            F[state] = [1]
            continue
        top = r == R
        diff = [0]*(r+2)
        if top:
            H, chi = [0]*(r+1), [0]*(r+1)
        for (u, k, i, j), f in F.items():
            if u >= r or k > h or i-k > I-h or j-k > J-h:
                continue
            n = Q[I-h][i-k]*S[J-h][j-k]
            if k < h:
                n *= q**i*s**j
            d = r-u
            w = (-1)**d*n
            if top:
                chi[d] += (-1)**u*n*f[0]
            for l, c in enumerate(f):
                v = w*c
                diff[l] -= v
                diff[l+d+1] += v
                if top:
                    H[l+d] += v
        F[state] = list(accumulate(diff[:-1]))
        if top:
            H = [c+v for c, v in zip(H, F[state])]
            chi[0] = (-1)**r*F[state][0]
    cp = from_roots([1] + [q**i for i in range(1,a)] + [s**j for j in range(1,b)])
    cc = from_roots([q**i for i in range(a-1)] + [s**j for j in range(b-1)])
    assert all(zero(c-p-k) for c,p,k in zip(chi, cp, cc+[0]))
    assert zero(H.pop()) and all(zero(c-v) for c,v in zip(H, reversed(H)))
    rem, G = H[:], []
    for k in range((R-1)//2+1):
        c = rem[k]
        G.append(c)
        for l in range(R-2*k):
            rem[k+l] -= c*comb(R-1-2*k, l)
    assert all(zero(v) for v in rem)
    return H, G

t, z = sp.symbols("t z")
def variations(signs):
    s = [int(sp.sign(c)) for c in signs if c != 0]
    return sum(a != b for a,b in zip(s,s[1:]))

sizes = (2,3,7,16,64,257)
stats, cache, minima, bad = Counter(), {}, {}, []
for a,b,q,s in product(range(3,7), range(3,7), sizes, sizes):
    H,G = chow(a,b,q,s)
    key = tuple(G)
    if key not in cache:
        P = sp.Poly.from_list(list(reversed(G)), t, domain=sp.QQ)
        chain = P.sturm()
        cache[key] = (P.degree(),
                      variations([p.LC()*(-1)**p.degree() for p in chain]),
                      variations([p.TC() for p in chain]))
    d, left, right = cache[key]
    r = a+b-1
    stats[r,d,left,right] += 1
    if d != (r-1)//2 or left-right != d or min(G) <= 0:
        bad.append(((a,b,q,s), H,G,(d,left,right)))
    if min(G) > 0:
        for i in range(1,d):
            entry = (Fraction(G[i]**2,G[i-1]*G[i+1]), (a,b,q,s,i))
            if r not in minima or entry < minima[r]:
                minima[r] = entry
    if (a,b,q,s) in ((3,5,2,2),(3,5,2,257)):
        print("sample (a,b,q,s), H and G ascending:", (a,b,q,s), H,G)
print("ordered grid (rank, gamma degree, V(-inf), V(0)):", sorted(stats.items()))
print("distinct G:", len(cache), "failures:", len(bad), bad[:3])
print("minimum gamma adjacent-square ratio by rank (floor to 1/1000, witness):",
      [(r, (1000*v.numerator)//v.denominator, w) for r,(v,w) in sorted(minima.items())])
print("global exact minimum:", min(minima.values()), flush=True)

svar = sp.Poly(z,z,domain=sp.ZZ)
H,G = chow(3,5,2,svar)
A,B,C,D = [sp.Poly(c,z,domain=sp.ZZ) for c in G]
disc = B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D
print("symbolic slice gamma coefficients:", [sp.factor(v.as_expr()) for v in (A,B,C,D)])
for label, p in zip(("A","B","C","D","discriminant"), (A,B,C,D,disc)):
    shift = p.shift(2)
    coeff = shift.all_coeffs()
    print(label, "degree, leading, value at 2, min shifted coeff, #nonpositive:",
          p.degree(), p.LC(), p.eval(2), min(coeff), sum(int(c <= 0) if isinstance(c,int) else int(bool(c <= 0)) for c in coeff))
print("discriminant factorization (factor degree, multiplicity, exact factor if short):",
      [(p.degree(),e,p.as_expr() if p.degree()<=4 else (p.LC(),p.TC()))
       for p,e in disc.factor_list()[1]], "content:", disc.factor_list()[0])
```
