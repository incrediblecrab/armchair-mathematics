```python
from functools import cache
from math import comb

K = 2128
A = [[1]]
for m in range(1, 9):
    prev = A[-1] + [0]
    A.append([(j + 1)*prev[j] + ((m - j)*prev[j-1] if j else 0)
              for j in range(m)])

@cache
def uniform_gamma(n):
    H = [comb(n-1, 9)] + [0]*9
    for j in range(9):
        c = comb(n, j)*comb(n-j-1, 9-j)
        for i, a in enumerate(A[j]):
            for d in range(1, 10-j):
                H[i+d] += c*a
    G = []
    for i in range(5):
        G.append(H[i])
        for j in range(10-2*i):
            H[i+j] -= G[i]*comb(9-2*i, j)
    assert not any(H)
    return tuple(G)

assert uniform_gamma(9) == (0,)*5

@cache
def endpoint(p, s):
    # s=12 is k=0; s=h is k=K (including omission at s=9).
    return tuple(a-b-K*c for a,b,c in zip(
        uniform_gamma(24+p), uniform_gamma(16+p), uniform_gamma(s)))

def newton_coeffs(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

# Each uniform gamma coefficient has degree <=9 in n by Prop. 6.9.
# The difference of its two translates has degree <=8 in p.
# Thus the first nine forward differences certify signs for unbounded p.
all_pass = True
print("t, target sign, minimizing endpoint s at p=0, minimum signed value at p=0,"
      " minimum signed forward difference of orders 1..8 (values scaled by denominator^4)")
for a, b, sign in [(-2,1,1), (-1,1,-1), (-1,8,1), (-1,32,-1), (0,1,1)]:
    rows = {}
    for s in (9,10,11,12):
        vals = [sign*sum(c*a**i*b**(4-i) for i,c in enumerate(endpoint(p,s)))
                for p in range(10)]
        d = newton_coeffs(vals)
        assert d[9] == 0
        rows[s] = d[:9]
    ref = rows[12][1:]
    assert all(row[1:] == ref for row in rows.values())
    smin = min(rows, key=lambda s: rows[s][0])
    print((a,b), sign, smin, rows[smin][0], min(ref))
    if rows[smin][0] <= 0 or min(ref) < 0:
        print("orders 1..8:", ref)
        all_pass = False
print("Alternating signs certified for every integer p>=0 and every real 0<=k<=2128:", all_pass)
```
