```python
from math import comb, gcd
from functools import reduce
from time import monotonic

def primitive(a):
    d = reduce(gcd, a, 0)
    return [v // d for v in a] if d > 1 else a

def negative_remainder(a, b):
    # Replacing the divisor by its negative does not change the remainder.
    if b[-1] < 0:
        b = [-v for v in b]
    while len(a) >= len(b):
        k = len(a) - len(b)
        d = gcd(a[-1], b[-1])
        u, v = b[-1] // d, a[-1] // d
        a = [u*w for w in a[:k]] + [u*w-v*z for w,z in zip(a[k:], b)]
        while a and a[-1] == 0:
            a.pop()
    return primitive([-v for v in a])

def variations(a):
    a = [v > 0 for v in a if v]
    return sum(u != v for u,v in zip(a, a[1:]))

def sturm(g):
    assert g[0] > 0 and g[-1] > 0
    p = primitive(g)
    seq = [p]
    if len(p) > 1:
        seq.append(primitive([i*p[i] for i in range(1,len(p))]))
        while len(seq[-1]) > 1:
            h = negative_remainder(seq[-2], seq[-1])
            if not h:
                import sympy as sp
                t = sp.Symbol("t")
                sf = sp.Poly.from_list(g[::-1], t).sqf_part()
                deg, nneg, _ = sturm(list(map(int, sf.all_coeffs()[::-1])))
                return deg, nneg, True
            seq.append(h)
    left = variations([(-1)**(len(f)-1)*f[-1] for f in seq])
    right = variations([f[0] for f in seq])
    return len(g)-1, left-right, False

def run(q, limit, seconds):
    start = monotonic()
    B, F = [[1]], [[1]]
    cases = repeated = 0
    for r in range(1, limit+1):
        row = B[-1]
        B.append([1]+[row[i-1]+q**i*row[i] for i in range(1,r)]+[1])
        AF = [None]
        for i in range(1,r+1):
            delta = [0]*(r+2)
            for j,c in enumerate(F[r-i]):
                v = (-1)**i*c
                delta[j] += v
                delta[j+i+1] -= v
            for j in range(1,r+1):
                delta[j] += delta[j-1]
            AF.append(delta[:r+1])
        f = [(-1)**r*int(j == r) -
             sum(B[r][i]*AF[i][j] for i in range(1,r+1))
             for j in range(r+1)]
        assert f.pop() == 0
        F.append(f)
        for s in range(r):
            h = [f[j]+sum(B[s][i]*AF[i][j] for i in range(1,s+1))
                 for j in range(r)]
            assert h == h[::-1]
            g = []
            for j in range((r-1)//2+1):
                g.append(h[j]-sum(c*comb(r-1-2*i,j-i) for i,c in enumerate(g)))
            if (r,s,q) == (7,6,2):
                assert g == [615195,6600833,11353866,1747565]
            deg, nneg, rep = sturm(g)
            cases += 1
            repeated += rep
            if nneg != deg:
                print("CANDIDATE (r,s,q)", (r,s,q), "H* ascending", h,
                      "gamma ascending", g, "square-free degree", deg,
                      "distinct negative roots", nneg, flush=True)
                raise SystemExit
        if r % 10 == 0:
            print("passed q", q, "through rank", r, flush=True)
        if monotonic()-start >= seconds:
            break
    print("EXACT PASS q", q, "all ranks 1..", r, "all 0<=s<r;",
          "cases", cases, "repeated gamma cases", repeated, flush=True)

for q, limit, budget in [(2,42,70),(3,34,40),(4,30,30),(5,26,20),
                          (8,24,16),(9,24,16),(16,22,14),(31,20,12),(64,20,12)]:
    run(q, limit, budget)
```
