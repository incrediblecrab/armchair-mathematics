```python
from math import comb
from collections import Counter
import sympy as sp

t = sp.Symbol("t")

def interval(rank, lower):
    # Propositions 4.6 and 4.7; lower lists (multiplicity, F* of lower interval).
    F = [0] * (rank + 1)
    H = [0] * (rank + 1)
    for count, f in lower:
        gap = rank - (len(f) - 1)
        assert gap > 0
        weight = count * (-1)**gap
        for j, c in enumerate(f):
            for i in range(gap + 1):
                F[j+i] -= weight * c
            H[j+gap] += weight * c
    H = [a+b for a, b in zip(F, H)]
    assert H[-1] == 0 and H[:-1] == H[-2::-1] and F == F[::-1]
    return F, H[:-1]

def gamma(H):
    d = len(H) - 1
    R = H.copy()
    G = []
    for j in range(d//2 + 1):
        a = R[j]
        G.append(a)
        for i in range(d-2*j+1):
            R[i+j] -= a * comb(d-2*j, i)
    assert not any(R)
    return G

def poly(c):
    return sp.Poly.from_list(c[::-1], t, domain=sp.QQ)

def variations(s):
    s = [a > 0 for a in s if a != 0]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm_data(c):
    P = poly(c)
    Q = P.exquo(P.gcd(P.diff()))
    seq = Q.sturm()
    return (Q.degree(),
            variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.TC() for f in seq]),
            variations([f.LC() for f in seq]))

def separators(c1, c2):
    # Find common rational points between successive negative roots.
    p, q = map(poly, (c1, c2))
    bounds = []
    for f in (p, q):
        I = f.intervals(eps=sp.Rational(1, 10**8))
        if len(I) != f.degree() or any(m != 1 or b >= 0 for (a,b),m in I):
            return None
        bounds.append([pair for pair, m in I])
    points = []
    for i in range(p.degree()-1):
        lo = max(B[i][1] for B in bounds)
        hi = min(B[i+1][0] for B in bounds)
        if lo >= hi:
            return None
        for den in range(1, 10001):
            num = sp.ceiling(hi * den) - 1
            if num > lo * den:
                points.append(sp.Rational(num, den))
                break
        else:
            points.append((lo + hi)/2)
    for f in (p, q):
        signs = [(-1)**f.degree()] + [sp.sign(f.eval(s)) for s in points] + [sp.sign(f.TC())]
        assert all(a*b == -1 for a,b in zip(signs, signs[1:]))
    return points

B = [[1]]
A = [1]
eulerian = {0: A}
for j in range(1, 13):
    f, h = interval(j, [(comb(j,i), B[i]) for i in range(j)])
    B.append(f)
    A = [(i+1)*(A[i] if i < len(A) else 0) +
         (j-i)*(A[i-1] if i else 0) for i in range(j)]
    assert h == A
    eulerian[j] = A

for r in range(7, 13):
    K = 1 << (r-1)
    W = {}
    for h in range(1, r-1):
        lower = [(comb(h,j)*2**j, B[j]) for j in range(h+1)]
        lower += [(comb(h,i), W[i]) for i in range(1,h)]
        W[h], _ = interval(h+1, lower)
    odd, _ = interval(r-1, [(comb(r,j), B[j]) for j in range(r-1)])
    common = [(comb(r,j)*2**j, B[j]) for j in range(r-1)]
    common += [(comb(r,i), W[i]) for i in W]

    def spike(k):
        return interval(r, common + [(K-k, odd), (r*k, B[r-1])])[1]

    H0, HK = spike(0), spike(K)
    Ar = eulerian[r]
    assert HK == [a+K*b for a,b in zip(H0, Ar)]
    G0, inc, GK = map(gamma, (H0, Ar, HK))
    print("r =", r, "G0 =", G0, "gamma increment =", inc, flush=True)
    stats = Counter()
    for k in range(K+1):
        H = [a+k*b for a,b in zip(H0, Ar)]
        G = gamma(H)
        assert G == [a+k*b for a,b in zip(G0, inc)] and min(G) > 0
        data = sturm_data(G)
        stats[data] += 1
        deg, vminus, vzero, vplus = data
        if vminus-vzero < deg:
            assert H == spike(k)
            print("COUNTEREXAMPLE:", r, k, "H ascending =", H, "G ascending =", G,
                  "(deg Q,V(-inf),V(0),V(+inf)) =", data, flush=True)
            raise SystemExit
    print("  (deg Q,V(-inf),V(0),V(+inf)): counts =", dict(stats))
    print("  common separators for G0,GK:", separators(G0, GK))
    print("  common separators for G0,increment:", separators(G0, inc), flush=True)
```
