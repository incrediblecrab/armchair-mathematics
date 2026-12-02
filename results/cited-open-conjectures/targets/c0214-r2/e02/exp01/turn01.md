```python
from math import factorial
from fractions import Fraction
from functools import cache
import sympy as sp

L = sp.Symbol("L")

def horner(c, x):
    y = 0
    for a in reversed(c):
        y = y*x + a
    return y

@cache
def basis(m):
    # Row j-1 contains the coefficients of D_m(L)/(L+j), in ascending order.
    d = [1]
    for j in range(1, m+1):
        d = [j*a+b for a, b in zip(d+[0], [0]+d)]
    rows = []
    for j in range(1, m+1):
        p = [0]*m
        p[-1] = 1
        for k in range(m-1, 0, -1):
            p[k-1] = d[k]-j*p[k]
        assert j*p[0] == d[0]
        rows.append(p)
    return rows

def connected(lam, mu):
    if len(lam) < 2:
        return False
    last = None
    for i, width in enumerate(lam):
        cut = mu[i] if i < len(mu) else 0
        if width == cut:
            if i < 2:
                return False
            continue
        lo, hi = i+cut, i+width-1
        if last is not None:
            row, a, b = last
            if row+1 != i or max(a, lo) > min(b, hi):
                return False
        last = i, lo, hi
    return True

def negative_integer(c):
    p = sp.Poly.from_list(c[::-1], L, domain=sp.ZZ)
    candidates = {0}
    for (lo, hi), mult in p.intervals(eps=sp.Rational(1, 4)):
        for end in (lo, hi):
            k = int(sp.floor(end))
            candidates.update(i for i in range(k-1, k+3) if i >= 0)
    return next((i for i in sorted(candidates) if horner(c, i) < 0), None)

def scan(q):
    parts = sorted((tuple(i for i in range(q, 0, -1) if mask >> (i-1) & 1)
                    for mask in range(1 << q)), key=lambda p: (sum(p), p))
    def diagram(p):
        return sum(((1 << a)-1) << (q*i) for i, a in enumerate(p))
    ds = list(map(diagram, parts))
    tails = [diagram(p[1:]) for p in parts]
    n = len(parts)
    lower = [[i for i in range(j) if not ds[i] & ~ds[j]] for j in range(n)]
    upper = [[] for _ in parts]
    for j, sub in enumerate(lower):
        for i in sub:
            upper[i].append(j)

    # Encode polynomial coefficients exactly as signed base-X digits. Across all
    # levels there are at most m! 2^(m-1) surjections (sort cells, then insert cuts).
    # Multiplication by binom(a+b,a) (1-x)^a costs at most another 2^(2m) in l1 norm.
    maxm = (q+1)*(q+2)//2
    shift = factorial(maxm).bit_length()+3*maxm+2
    X = 1 << shift
    mask = X-1

    # Before v enters a threshold ideal, its partition is alpha; afterwards
    # it is (q+1,beta). The crossing is allowed iff tail(alpha) is inside beta.
    # With M the strict inclusion matrix, solve
    # R = B - (1-x) M R - x R M, B[alpha,beta]=[tail(alpha) inside beta].
    # Each refined count A[a,b] then contributes
    # (-1)^(a+b) binom(a+b,a) (1-x)^a x^b A[a,b] to R.
    # Integrating x^L R from 0 to 1 gives exactly the proposed H(L).
    cols = []
    count = mixed = zero_at_0 = 0
    least0 = least32 = None
    for j, beta in enumerate(parts):
        col = [0]*n
        prev = [cols[k] for k in lower[j]]
        for i in range(n-1, -1, -1):
            if tails[i] & ~ds[j]:
                continue
            left = sum(col[k] for k in upper[i])
            right = sum(v[i] for v in prev)
            col[i] = 1-left+((left-right) << shift)
        cols.append(col)
        if not beta or beta[0] != q:
            continue
        lam = (q+1,)+beta
        for i, mu in enumerate(parts):
            if tails[i] & ~ds[j] or not connected(lam, mu):
                continue
            m = sum(lam)-sum(mu)
            packed = col[i]
            c = [0]*m
            for row in basis(m):
                r = packed & mask
                if r >= X//2:
                    r -= X
                packed = (packed-r) >> shift
                if r:
                    c = [a+r*b for a,b in zip(c,row)]
            assert packed == 0
            count += 1
            if min(c) < 0:
                mixed += 1
                bad = negative_integer(c)
                if bad is not None:
                    value = Fraction(horner(c,bad)*factorial(bad), factorial(bad+m))
                    print("NEGATIVE: core, mu, L, H =", lam, mu, bad, value, flush=True)
                    return False
            zero_at_0 += c[0] == 0
            h0 = Fraction(c[0], factorial(m))
            h32 = Fraction(horner(c,32)*factorial(32), factorial(32+m))
            if least0 is None or h0 < least0[0]:
                least0 = (h0, lam, mu)
            if least32 is None or h32 < least32[0]:
                least32 = (h32, lam, mu)
            if lam == (9,8,7,5,3,1) and mu == (7,4,2):
                num = sp.Poly.from_list(c[::-1], L).as_expr()
                den = sp.prod(L+k for k in range(1,m+1))
                print("Irregular example:", lam, mu, "H(L) =", sp.factor(num/den), flush=True)
    print("q =", q, "cores =", count, "needed root test =", mixed,
          "H(0)=0 =", zero_at_0, "min H(0) =", least0,
          "min H(32) =", least32, flush=True)
    return True

for q in range(1,9):
    if not scan(q):
        break
```
