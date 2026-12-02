```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic

def variations(signs):
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_certificate(g, bits):
    # Enclose coefficients of the monic Sturm chain in integer intervals / S.
    # Return None if a required sign cannot be certified at this precision.
    S = 1 << bits
    m = len(g) - 1
    def monic(p):
        return ([(v*S)//p[-1] for v in p],
                [-((-v*S)//p[-1]) for v in p])
    al, ah = monic(g)
    bl, bh = monic([i*g[i] for i in range(1, m+1)])
    if al[0] <= 0 or bl[0] <= 0:
        return None
    inf_signs = [(-1)**m, (-1)**(m-1)]
    zero_signs = [1, 1]
    while len(bl) > 1:
        # For monic a,b of consecutive degrees, -rem(a,b)=(t+beta)b-a.
        beta_l, beta_h = al[-2]-bh[-2], ah[-2]-bl[-2]
        if beta_l < 0:
            return None
        rl, rh = [], []
        for j in range(len(bl)-1):
            lo = ((beta_l*bl[j]) >> bits) - ah[j] + (bl[j-1] if j else 0)
            hi = -((-beta_h*bh[j]) >> bits) - al[j] + (bh[j-1] if j else 0)
            if lo <= 0:
                return None
            rl.append(lo)
            rh.append(hi)
        inf_signs.append((-1)**(len(rl)-1))
        zero_signs.append(1)
        # The leading coefficient of the negative remainder is strictly positive,
        # so dividing by it preserves all Sturm signs.
        il = (S*S)//rh[-1]
        ih = -((-S*S)//rl[-1])
        al, ah = bl, bh
        bl = [(v*il) >> bits for v in rl[:-1]] + [S]
        bh = [-((-v*ih) >> bits) for v in rh[:-1]] + [S]
    # The chain reached a nonzero constant: gcd(g,g')=1.
    return m, variations(inf_signs), variations(zero_signs)

N = 256
C = [[comb(i, j) for j in range(i+1)] for i in range(N+1)]
P, stirling = [None, [1]], [0, 1]
start = monotonic()
last = 79
for n in range(2, N+1):
    stirling = [0] + [stirling[k-1] + (k*stirling[k] if k<n else 0)
                      for k in range(1, n+1)]
    diff = [0]*(n+1)
    diff[n-1] = (-1)**(n-1)
    diff[n] = -diff[n-1]
    for k in range(1, n):
        d = n-k
        c = (-1)**(d+1)*stirling[k]
        for j, v in enumerate(P[k]):
            z = c*v
            diff[j] += z
            diff[j+d+1] -= z
    p = list(accumulate(diff))
    assert p[-2:] == [0, 0]
    p = p[:-2]
    P.append(p)
    assert p == p[::-1] and p[0] == factorial(n-1)
    if n < 80 and n != 9:
        continue
    D = n-2
    g = []
    for j in range(D//2+1):
        g.append(p[j] - sum(v*C[D-2*i][j-i] for i, v in enumerate(g)))
    if n == 9:
        assert g == [40320, 2055688, 10985234, 7418160]
    assert all(v > 0 for v in g)
    for bits in (8*n, 16*n, 32*n, 64*n):
        result = sturm_certificate(g, bits)
        if result is not None:
            break
    if result is None:
        print("Unresolved sign, not a deficient count: n =", n, flush=True)
        break
    assert result == (D//2, D//2, 0)
    if n >= 80:
        last = n
    if n in (9, 80, 81, N) or n % 25 == 0:
        print("n, sqf-degree, V(-inf), V(0), bits:", n, *result, bits,
              "seconds:", round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 210:
        break
print("Consecutive exact Sturm certificates: 80 through", last)
```
