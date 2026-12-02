```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic

def sturm_endpoints(g, bits):
    # All bounds are integers representing multiples of 2**(-bits).
    unit = 1 << bits
    m = len(g) - 1
    def monic(p):
        return ([v * unit // p[-1] for v in p],
                [-((-v * unit) // p[-1]) for v in p])

    al, ah = monic(g)
    bl, bh = monic([i*g[i] for i in range(1, m+1)])
    if min(al + bl) <= 0:
        return None
    degrees = [m, m-1]
    while len(bl) > 1:
        # For monic a,b of consecutive degrees, -rem(a,b)=(t+q)b-a.
        qlo, qhi = al[-2] - bh[-2], ah[-2] - bl[-2]
        if qlo < 0:
            return None
        lo, hi = [], []
        for j in range(len(bl)-1):
            l = ((qlo*bl[j]) >> bits) + (bl[j-1] if j else 0) - ah[j]
            h = -((-qhi*bh[j]) >> bits) + (bh[j-1] if j else 0) - al[j]
            if l <= 0:
                return None
            lo.append(l)
            hi.append(h)
        # Positive leading coefficient: monic normalization preserves Sturm signs.
        degrees.append(len(lo)-1)
        il = (unit*unit) // hi[-1]
        ih = -((-unit*unit) // lo[-1])
        al, ah = bl, bh
        bl = [(v*il) >> bits for v in lo[:-1]] + [unit]
        bh = [-((-v*ih) >> bits) for v in hi[:-1]] + [unit]
    # The last remainder is a nonzero constant, so g is square-free.
    vminus = sum((a-b) % 2 for a, b in zip(degrees, degrees[1:]))
    return m, vminus, 0  # Every constant term was certified positive.

start = monotonic()
N = 384
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
P, S = [None, [1]], [0, 1]
last = 80
for n in range(2, N+1):
    S = [0] + [S[k-1] + (k*S[k] if k < n else 0) for k in range(1,n+1)]
    diff = [0]*(n+1)
    diff[n-1] = (-1)**(n-1)
    diff[n] = -diff[n-1]
    for k in range(1,n):
        d = n-k
        c = (-1)**(d+1)*S[k]
        for j, v in enumerate(P[k]):
            z = c*v
            diff[j] += z
            diff[j+d+1] -= z
    p = list(accumulate(diff))
    assert p[-2:] == [0,0]
    p = p[:-2]
    assert p == p[::-1] and p[0] == factorial(n-1)
    P.append(p)
    if n < 81 and n != 9:
        continue
    D = n-2
    g = []
    for j in range(D//2+1):
        g.append(p[j] - sum(v*C[D-2*i][j-i] for i,v in enumerate(g)))
    if n == 9:
        assert g == [40320, 2055688, 10985234, 7418160]
    assert min(g) > 0
    for bits in (8*n, 16*n, 32*n, 64*n):
        result = sturm_endpoints(g, bits)
        if result is not None:
            break
    if result is None:
        print("Unresolved interval signs, not a deficient Sturm count: n =", n, flush=True)
        break
    assert result == (D//2, D//2, 0)
    if n >= 81:
        last = n
    if n in (9,81,N) or n % 32 == 0:
        print("n, square-free degree, V(-inf), V(0):", n, *result,
              "elapsed:", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 210:
        break
print("Including the preceding exact run: every n from 9 through", last,
      "has (sqf degree,Vminus,Vzero)=(floor((n-2)/2),floor((n-2)/2),0).")
```
