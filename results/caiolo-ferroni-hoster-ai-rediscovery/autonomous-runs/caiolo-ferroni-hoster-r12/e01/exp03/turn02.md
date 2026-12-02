```python
from math import comb, gcd
from functools import reduce
from time import monotonic
import sympy as sp

def family(q, limit):
    B = [[1]]
    F = [[1]]
    for r in range(1, limit + 1):
        B.append([1] + [B[-1][i-1] + q**i * B[-1][i]
                        for i in range(1, r)] + [1])
        AF = [None]
        for i in range(1, r + 1):
            delta = [0] * (r + 2)
            for j, c in enumerate(F[r-i]):
                v = (-1)**i * c
                delta[j] += v
                delta[j+i+1] -= v
            total = 0
            ai = []
            for v in delta[:-1]:
                total += v
                ai.append(total)
            AF.append(ai)
        f = [(-1)**r * int(j == r) -
             sum(B[r][i] * AF[i][j] for i in range(1, r+1))
             for j in range(r+1)]
        assert f[-1] == 0
        F.append(f[:-1])
        for s in range(r):
            h = [f[j] + sum(B[s][i] * AF[i][j] for i in range(1, s+1))
                 for j in range(r)]
            assert h == h[::-1]
            rem, g = h[:], []
            for i in range((r-1)//2+1):
                c = rem[i]
                g.append(c)
                for k in range(r-2*i):
                    rem[i+k] -= comb(r-1-2*i, k)*c
            assert not any(rem)
            yield r, s, h, g

def primitive(p):
    content = reduce(gcd, p, 0)
    return [v//content for v in p] if content > 1 else p

def negrem(a, b):
    # Positive scaling at every pseudo-division step preserves Sturm signs.
    b = b if b[-1] > 0 else [-v for v in b]
    while len(a) >= len(b):
        k = len(a) - len(b)
        common = gcd(a[-1], b[-1])
        m, n = b[-1]//common, a[-1]//common
        a = [m*v for v in a[:k]] + [m*v-n*w for v,w in zip(a[k:], b)]
        while a and not a[-1]:
            a.pop()
    return primitive([-v for v in a])

def variations(signs):
    signs = [v > 0 for v in signs if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm_negative(g):
    assert g[0] and g[-1]
    p = primitive(g)
    seq = [p]
    if len(p) > 1:
        seq.append(primitive([i*p[i] for i in range(1,len(p))]))
        while len(seq[-1]) > 1:
            rem = negrem(seq[-2], seq[-1])
            if not rem:
                break
            seq.append(rem)
    if len(seq[-1]) > 1:
        t = sp.Symbol("t")
        sf = sp.Poly.from_list(g[::-1], t).sqf_part()
        _, n, _ = sturm_negative(list(map(int, sf.all_coeffs()[::-1])))
        return sf.degree(), n, True
    neginf = [(-1)**(len(f)-1)*f[-1] for f in seq]
    atzero = [f[0] for f in seq]
    return len(g)-1, variations(neginf)-variations(atzero), False

start = monotonic()
for q, limit in [(2,42),(3,32),(4,30),(5,26),(8,24),(9,24),(16,22),(31,20),(64,20)]:
    tested = repeated = 0
    for r,s,h,g in family(q, limit):
        degree, nneg, rep = sturm_negative(g)
        tested += 1
        repeated += rep
        if degree != nneg:
            print("CANDIDATE r,s,q =", (r,s,q), "H* ascending =", h,
                  "gamma ascending =", g, "square-free degree =", degree,
                  "distinct negative roots =", nneg, flush=True)
            raise SystemExit
        if r % 10 == 0 and s == r-1:
            print("through rank", r, "q", q, "cases", tested, flush=True)
        if monotonic()-start > 235 and s == r-1:
            print("time cutoff at completed rank", r, "q", q,
                  "cases at this q", tested, "repeated gamma cases", repeated, flush=True)
            raise SystemExit
    print("PASS q", q, "all ranks 1..", limit, "all 0<=s<r;",
          "cases", tested, "repeated gamma cases", repeated, flush=True)
```
