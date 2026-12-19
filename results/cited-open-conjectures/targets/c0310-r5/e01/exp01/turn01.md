```python
from functools import lru_cache
from math import factorial, prod
from operator import mul
import sys

sys.set_int_max_str_digits(0)

@lru_cache(None)
def moment(n, K):
    p = [1] + [0] * K
    for h in range(1, n + 1):
        for j in range(min(h, K), 0, -1):
            p[j] = h * p[j] + (n + 1 - h) * p[j - 1]
        p[0] *= h
    return p

def condense(a, b, c, e, d, K):
    q = []
    assert d[0] > 0
    for k in range(K + 1):
        z = sum(map(mul, a[:k+1], b[k::-1])) - sum(map(mul, c[:k+1], e[k::-1]))
        z -= sum(map(mul, q, d[k:0:-1]))
        v, rem = divmod(z, d[0])
        assert rem == 0
        q.append(v)
    return q

def scan(u, v, R, lo, hi, K, parity=False):
    L = u + v
    N = hi + L * (R - 1)
    cur = [moment(s, K) for s in range(lo, N + 1)]
    prev = [[1] + [0] * K] * len(cur)
    minors = coeffs = zeros = drops = 0
    for r in range(2, R + 1):
        nxt = [condense(cur[i], cur[i+L], cur[i+u], cur[i+v], prev[i+L], K)
               for i in range(len(cur) - L)]
        prev, cur = cur, nxt
        for s in range(lo, hi + 1):
            if parity and (r % 4 != 2 or s % 2 != 1):
                continue
            p = cur[s - lo]
            D = r*s + L*r*(r-1)//2
            stop = min(K, D//2)
            if parity:
                assert stop == D//2
            if u == 1:
                assert p[0] == v**(r*(r-1)//2) * prod(
                    factorial(j) * factorial(s + v*j) for j in range(r))
            minors += 1
            coeffs += stop + 1
            for k, x in enumerate(p[:stop+1]):
                if x < 0:
                    print("NEGATIVE (u,v,r,s,k), D, coefficient:",
                          (u,v,r,s,k), D, x, flush=True)
                    raise SystemExit
                zeros += x == 0
                drops += k > 0 and x < p[k-1]
            if (u,v,r,s) in {(1,1,5,0), (1,2,3,4), (3,3,2,1), (3,3,6,1)}:
                k = D//2 if parity else r-1
                print("sample (u,v,r,s,k), coefficient:", (u,v,r,s,k), p[k], flush=True)
    print("scan (u,v,R,lo,hi,K,parity); minors, half-coefficients tested, zeros, adjacent drops:",
          (u,v,R,lo,hi,K,parity), minors, coeffs, zeros, drops, flush=True)

scan(1, 1, 24, 0, 0, 23)
scan(1, 2, 14, 0, 96, 7)
scan(1, 2, 8, 240, 252, 5)
scan(3, 3, 6, 1, 11, 78, parity=True)
```
