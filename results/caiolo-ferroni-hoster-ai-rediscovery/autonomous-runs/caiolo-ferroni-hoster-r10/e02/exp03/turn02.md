```python
from fractions import Fraction
from functools import cache
from math import comb, factorial

N = 18
@cache
def S(n, b):
    if n == b == 0:
        return 1
    if not 1 <= b <= n:
        return 0
    return b*S(n-1, b) + S(n-1, b-1)

def gamma(h):
    a = list(h)
    r = len(h)-1
    g = []
    for j in range(r//2+1):
        c = a[j]
        g.append(c)
        for i in range(r-2*j+1):
            a[i+j] -= c*comb(r-2*j, i)
    assert not any(a)
    return g

def endpoints(m):
    full, slope, out = {1: [1]}, {1: [0]}, {}
    for n in range(2, N+1):
        pair = []
        for k in (0, n):
            # V minus the contribution of the unique top.
            h = [-(-1)**n]*n
            for b in range(1, n):
                d = n-b
                nonempty = sum((k if z == 1 else comb(n, z)) *
                               S(n-z, b)*m**(d-z) for z in range(1, d+1))
                total = nonempty + m**d*S(n, b)
                # With empty zero set, each unmarked singleton removes one
                # slope from the full-endpoint contraction polynomial.
                lost = m**d*(n-k)*S(n-1, b-1)
                assert b != 1 or lost == 0
                for i in range(b):
                    v = -(-1)**d*(total*full[b][i] - lost*slope[b][i])
                    for j in range(d+1):
                        h[i+j] += v
            assert h == h[::-1]
            pair.append(h)
            out[n, k] = gamma(h)
        full[n] = pair[1]
        diff = [b-a for a, b in zip(*pair)]
        assert all(v % n == 0 for v in diff)
        slope[n] = [v//n for v in diff]
    return out

# Every transition to b>0 has m-degree <= n-b; its tail has
# m-degree <= b-1 by induction. The top has multiplicity one.
# Thus n samples suffice for every gamma coefficient at rank n.
samples = {m: endpoints(m) for m in (*range(2, N+2), 32)}
assert [5*a+4*b for a, b in zip(samples[2][9, 0], samples[2][9, 9])] == [
    9*v for v in (24324300, 1699988622, 13411022368, 17561954496, 2079866880)]

def shifted_coeffs(values):
    # Convert exact forward differences at m=2 to powers of y=m-2.
    v, basis, ans = values[:], [1], [0]*len(values)
    for j in range(len(values)):
        a, rem = divmod(v[0], factorial(j))
        assert not rem
        for i, c in enumerate(basis):
            ans[i] += a*c
        basis = [a-j*b for a, b in zip([0]+basis, basis+[0])]
        v = [b-a for a, b in zip(v, v[1:])]
    return ans

def scaled_eval(g, q):
    a, b = q.numerator, q.denominator
    return sum(c*a**i*b**(len(g)-1-i) for i, c in enumerate(g))

old = {
    9: [-5,-2,0], 10: [-6,-3,-1], 11: [-6,-3,-1,1],
    12: [-7,-4,-2,0], 13: [-8,-4,-2,-1,1], 14: [-9,-5,-3,-1,0],
    15: [-9,-5,-3,-2,0,2], 16: [-10,-6,-4,-2,-1,1],
    17: [-11,-6,-4,-3,-1,0,2], 18: [-11,-7,-4,-3,-2,0,1]
}
for n in range(9, N+1):
    d = (n-1)//2
    ends = []
    for k in (0, n):
        cols = [shifted_coeffs([samples[m][n, k][j] for m in range(2, n+2)])
                for j in range(d+1)]
        assert [sum(c*30**i for i, c in enumerate(col)) for col in cols] == samples[32][n, k]
        ends.append(list(zip(*cols)))  # [power of m-2][power of gamma variable]
    def cert(q, sign):
        rows = [[sign*scaled_eval(g, q) for g in end] for end in ends]
        return all(row[0] > 0 and min(row) >= 0 for row in rows)
    cuts = [-Fraction(2)**e for e in old[n]]
    if not all(cert(q, (-1)**j) for j, q in enumerate(cuts, 1)):
        cuts = []
        for e in range(-24, 10):
            for j in range(64):
                q = -Fraction(2)**e*Fraction(64+j, 64)
                if cert(q, (-1)**(1+len(cuts))):
                    cuts.append(q)
                    if len(cuts) == d-1:
                        break
            if len(cuts) == d-1:
                break
    if len(cuts) != d-1:
        print("No full coefficientwise separator certificate:", n, [str(q) for q in cuts])
        continue
    rows = []
    for end in ends:
        rows.extend(([g[0] for g in end], [g[-1] for g in end]))
        for j, q in enumerate(cuts, 1):
            rows.append([(-1)**j*scaled_eval(g, q) for g in end])
    assert all(row[0] > 0 and min(row) >= 0 for row in rows)
    print("ALL m >= 2:", n, "separators:", [str(q) for q in cuts],
          "signed shifted coefficients:", sum(map(len, rows)),
          "zeros:", sum(row.count(0) for row in rows), "minimum:", min(map(min, rows)))
```
