```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb
import sympy as sp

def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a, b, shift=0, scale=1):
    if b and scale:
        a.extend([0] * max(0, shift + len(b) - len(a)))
        for j, v in enumerate(b):
            a[j + shift] += scale * v

def horizontal(base, size):
    def rec(i, left, lower):
        if i == len(base):
            v = ((base[0] if base else 0) + left,) + lower
            yield tuple(x for x in v if x)
            return
        old = base[i+1] if i+1 < len(base) else 0
        for inc in range(min(left, base[i]-old) + 1):
            yield from rec(i+1, left-inc, lower+(old+inc,))
    yield from rec(0, size, ())

@cache
def KF(shape, wt):
    assert sum(shape) == sum(wt)
    if shape == wt:
        return (1,)
    if len(shape) > len(wt) or any(x < y for x,y in zip(accumulate(shape), accumulate(wt))):
        return ()
    out = []
    # Morris recurrence for the ordinary Kostka-Foulkes polynomial.
    for i, row in enumerate(shape):
        d = row-i-wt[0]
        if d < 0:
            break
        base = tuple(x+1 for x in shape[:i]) + shape[i+1:]
        for v in horizontal(base, d):
            add(out, KF(v, wt[1:]), d, (-1)**i)
    ans = trim(out)
    assert all(x >= 0 for x in ans)
    return ans

def conj(p):
    return tuple(sum(x >= j for x in p) for j in range(1, max(p)+1))

def layers(mu, lam):
    alpha, beta = conj(lam), conj(mu)
    f = KF(alpha, beta)
    g = []
    # Duality: F=c'_beta(t,q) [P_beta(t,q)]s_alpha.
    # Differentiating (2.1) at t=0 inserts -p_1 d/dp_1.
    for col, mult in Counter(beta).items():
        delta = list(beta)
        delta.remove(col)
        if col > 1:
            delta.append(col-1)
        for j in range(mult):
            add(g, f, j, -1)  # derivative of c'_beta
        for old, copies in Counter(delta).items():
            if old+1 <= col:
                continue
            eta = delta.copy()
            eta.remove(old)
            eta.append(old+1)
            u = KF(alpha, tuple(sorted(eta, reverse=True)))
            # Down eta -> delta: 1-q^copies. Up delta -> beta: [mult]_q.
            for j in range(mult):
                add(g, u, j, -1)
                add(g, u, j+copies, 1)
    return f, trim(g)

def L(a, d, n):
    return sum(c*comb(d-i+n-1, n-1) for i,c in enumerate(a) if i <= d and c)

def band(mu, lam, kmin):
    f, g = layers(mu, lam)
    n = sum(mu)
    H = max(len(f)-1, len(g)-1, kmin)
    def minimum(h):
        k = max(kmin, h+1)
        return L(f, k+h, n) + L(g, h, n)
    finite = [minimum(h) for h in range(H+1)]
    # For h=H+x, compute (n-1)! times the tail polynomial in ordinary powers of x.
    tail = []
    for a, slope, offset in ((f,2,1), (g,1,0)):
        for j,c in enumerate(a):
            if not c:
                continue
            prod = [c]
            for i in range(1, n):
                b = []
                add(b, prod, 0, slope*H+offset-j+i)
                add(b, prod, 1, slope)
                prod = b
            add(tail, prod)
    tail = trim(tail)
    for x0 in (0,1,3):
        assert sum(c*x0**i for i,c in enumerate(tail)) == sp.factorial(n-1)*minimum(H+x0)
    signs = [1 if c>0 else -1 for c in reversed(tail) if c]
    var = sum(a!=b for a,b in zip(signs, signs[1:]))
    roots = []
    if var:
        x = sp.Symbol('x')
        p = sp.Poly.from_list(list(reversed(tail)), x)
        roots = p.intervals(inf=0, eps=sp.Rational(1,4))
        end = H + 2 + max([int(sp.ceiling(b)) for (a,b),m in roots]+[0])
        finite.extend(minimum(h) for h in range(H+1,end+1))
    first = next(((h,v) for h,v in enumerate(finite) if v), None)
    neg = next(((h,max(kmin,h+1),v) for h,v in enumerate(finite) if v<0), None)
    print("n,kmin,H:", n,kmin,H, "F0:", f, "F1:", g)
    print("worst-k minima h=0..9:", [minimum(h) for h in range(10)])
    print("first nonzero (h,M), negative (h,k,M):",first,neg,
          "tail degree, leading coefficient, sign variations:",len(tail)-1,tail[-1] if tail else 0,var,
          "positive-ray root intervals:",roots, flush=True)

for r in (1,2):
    band((7,)*r+(3,)*r+(2,)*r, (3,)*(4*r), 3)
```
