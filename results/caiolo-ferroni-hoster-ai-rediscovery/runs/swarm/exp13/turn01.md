```python
from math import comb, gcd
from itertools import accumulate
from time import monotonic
import sympy as sp

start = monotonic()
H = {("D", 0, 0): (1,)}
z = sp.Symbol("z")

def weights(a, b):
    for j in range(b + 1):
        m, c = b - j, comb(b, j)
        J = [0] * (a + m + 1)
        S = J.copy()
        for h in range(a + 1):
            k = c * comb(a, h)
            for l in range(m + 1):
                w = k * comb(m, l)
                J[h+l] += w * 3**l
                S[h+l] += (w << (a-h)) * 3**m
        for i in range(len(J)):
            U = c * 3**m if i == a+m else 0
            yield i, j, J[i], S[i], U

def chow(t, a, b, W):
    r = a + 2*b + (t != "D")
    diff = [0] * (r+2)
    diff[r] = (-1)**r
    for i, j, J, S, U in W:
        if t == "D":
            terms = (("D", J),)
        elif t == "1":
            terms = (("D", J), ("1", S))
        else:
            terms = (("D", J-U), ("1", S-U), ("0", U))
        for s, w in terms:
            d = r - (i + 2*j + (s != "D"))
            if not w or not d:
                continue
            assert d > 0 and w > 0
            if d % 2 == 0:
                w = -w
            for k, v in enumerate(H[s, i, j]):
                y = w*v
                diff[k] += y
                diff[k+d+1] -= y
    p = list(accumulate(diff))[:r+1]
    assert p.pop() == 0 and p == p[::-1]
    expected = 2**b if t == "D" else 2**a * 3**b - (t == "0") * 2**b
    assert p[0] == expected
    return tuple(p)

def gamma(p):
    n = len(p)-1
    g = []
    for k in range(n//2+1):
        g.append(p[k] - sum(v*comb(n-2*j, k-j) for j, v in enumerate(g)))
    assert min(g) > 0
    return tuple(g)

def primitive(p):
    c = gcd(*p)
    return [v//c for v in p] if c > 1 else p

def variations(signs):
    signs = [v for v in signs if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    # Positive rescalings of the ordinary signed Sturm remainders.
    p = primitive(list(reversed(g)))
    q = primitive([v*(len(p)-1-i) for i, v in enumerate(p[:-1])])
    seq = [p]
    while q:
        seq.append(q)
        A = p[:]
        b = q[0]
        while len(A) >= len(q):
            a = A[0] if b > 0 else -A[0]
            A = [v*abs(b) for v in A]
            for i, v in enumerate(q):
                A[i] -= a*v
            k = next((i for i,v in enumerate(A) if v), len(A))
            A = A[k:]
        p, q = q, primitive([-v for v in A]) if A else []
    if len(seq[-1]) > 1:
        f = sp.Poly.from_list(list(reversed(g)), z)
        factors = f.sqf_list()[1]
        return sum(m * sturm(tuple(map(int, reversed(h.all_coeffs()))))[0]
                   for h, m in factors), False, None
    sg = lambda v: (v > 0) - (v < 0)
    left = variations([sg(s[0])*(-1)**(len(s)-1) for s in seq])
    right = variations([sg(s[-1]) for s in seq])
    return left-right, True, (left,right)

total = roots = repeated = 0
last = 0
for n in range(55):
    for b in range(n//2+1):
        a = n-2*b
        W = list(weights(a,b))
        for t in ("D","1","0"):
            if t == "D" and n == 0 or t == "0" and a+b == 0:
                continue
            H[t,a,b] = chow(t,a,b,W)
        if (a,b) == (2,0):
            assert H["0",a,b] == (3,11,3)
        if a < 2 or b < 1 or 2*a+3*b <= 14:
            continue
        p = H["0",a,b]
        g = gamma(p)
        count, simple, ends = sturm(g)
        total += 1
        roots += count
        repeated += not simple
        if count != len(g)-1:
            print("COUNTEREXAMPLE", (a,b), "H ascending", p, "gamma", g,
                  "negative gamma roots with multiplicity", count, "Sturm endpoints", ends, flush=True)
            raise SystemExit
        if (a,b) in {(3,3),(6,2),(4,3),(2,4),(12,9),(16,16)}:
            print("sample", (a,b), "rank", n+1, "Sturm", ends,
                  "gamma ascending" if n <= 10 else "gamma constant",
                  g if n <= 10 else g[0], flush=True)
    last = n
    if n in (20,32,44,54) or monotonic()-start > 240:
        print("through a+2b =", n, "cases", total, "negative gamma roots", roots,
              "nonsquarefree", repeated, "elapsed", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 240:
        break
print("DONE", last, total, roots, repeated)
```
