```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb
from time import monotonic
import sympy as sp

# c = -1: direct sum of a bridges and b triangles.
# c = 0,1: theta with a length-two paths, b length-three paths,
#          and c direct pole edges.
@cache
def terms(separate, a, b):
    if not (a or b):
        return {(0, 0): 1}
    if a:
        prev = terms(separate, a-1, b)
        factors = [(0, 0, 2 if separate else 1), (1, 0, 1)]
    else:
        prev = terms(separate, 0, b-1)
        factors = [(0, 0, 3 if separate else 1), (1, 0, 3), (0, 1, 1)]
    out = Counter()
    for (i, j), n in prev.items():
        for u, v, k in factors:
            out[i+u, j+v] += n*k
    return dict(out)

def rank(c, a, b):
    return int(c >= 0) + a + 2*b

@cache
def H(c, a, b):
    r = rank(c, a, b)
    if r == 0:
        return (1,)
    p = [0]*(r+2)  # (1-x)H, initialized with (1-x)(-x)^r
    p[r] = (-1)**r
    p[r+1] = -p[r]

    def contribute(k, i, j, n):
        d = r - rank(k, i, j)
        if not d:
            assert (k, i, j, n) == (c, a, b, 1)
            return
        assert d > 0
        w = n if d % 2 else -n
        for e, h in enumerate(H(k, i, j)):
            v = w*h
            p[e] += v
            p[e+d+1] -= v

    if c >= 0:
        for (i, j), n in terms(True, a, b).items():
            direct = int(c == 1 or i+j < a+b)
            contribute(direct, i, j, n)
    for (i, j), n in terms(False, a, b).items():
        if c != 0 or i+j < a+b:
            contribute(-1, i, j, n)

    q = tuple(accumulate(p))
    assert q[r:] == (0, 0)
    q = q[:r]
    expected_constant = 2**b if c < 0 else 2**a * 3**b - (c == 0)*2**b
    assert q[0] == expected_constant and q == q[::-1] and min(q) > 0
    return q

def gamma(h):
    d = len(h)-1
    rem = list(h)
    g = []
    for i in range(d//2+1):
        v = rem[i]
        g.append(v)
        for j in range(d-2*i+1):
            rem[i+j] -= v*comb(d-2*i, j)
    assert not any(rem)
    return g

z = sp.Symbol("z")
def sturm(coeff):
    f = sp.Poly.from_list(coeff[::-1], z, domain=sp.ZZ).primitive()[1]
    if f.degree() == 0:
        return (0, 0, 0)
    A, B = f, f.diff().primitive()[1]
    seq = [A, B]
    while B.degree() > 0:
        # Positive leading coefficient on the divisor makes prem a
        # positive multiple of the ordinary rational remainder.
        R = -A.prem(B if B.LC() > 0 else -B)
        if R.is_zero:
            return sturm([int(t) for t in reversed(f.exquo(B).all_coeffs())])
        A, B = B, R.primitive()[1]
        seq.append(B)
    def variations(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (f.degree(),
            variations(p.LC()*(-1)**p.degree() for p in seq),
            variations(p.TC() for p in seq))

def search():
    control = gamma(H(0, 4, 0))
    print("K2,4 H G discriminant:", H(0, 4, 0), control,
          control[1]**2-4*control[0]*control[2], flush=True)
    tested = mixed = 0
    start = monotonic()
    for r in range(2, 56):
        for b in range((r-1)//2+1):
            a = r-1-2*b
            h = H(0, a, b)
            g = gamma(h)
            m, left, right = sturm(g)
            tested += 1
            mixed += int(a*b > 0)
            if (a, b) in {(2, 1), (1, 2), (2, 2), (3, 3)}:
                print("sample a,b,H,G,(sqfdeg,V(-inf),V(0)):", a, b, h, g,
                      (m, left, right), flush=True)
            if left-right != m or min(g) <= 0:
                print("INVESTIGATE", a, b, "H", h, "G", g,
                      "G Sturm", (m, left, right), "H Sturm", sturm(list(h)),
                      flush=True)
                return
        if r % 5 == 0:
            print("through rank", r, "tested", tested, "mixed", mixed,
                  "seconds", round(monotonic()-start, 1), flush=True)
        if monotonic()-start > 210:
            break
    print("COMPLETE through rank", r, "total", tested, "mixed", mixed, flush=True)

search()
```
