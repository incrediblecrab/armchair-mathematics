```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic

N = 320
choose = [[comb(i, j) for j in range(i + 1)] for i in range(N + 1)]

def gamma_rows():
    c, R = [0, 1], [None, [1]]
    for n in range(2, N + 1):
        c = [0] + [(n-1)*c[k] + c[k-1] for k in range(1, n)] + [1]
        d = n - 2
        diff, h = [0]*(d+2), [0]*(d+1)
        for k in range(1, n):
            gap = n-k
            for j, v in enumerate(R[k]):
                w = c[k]*v
                h[j] += w
                if gap >= 2:
                    diff[j+1] += w
                    diff[j+gap] -= w
        rn = list(accumulate(diff))[:-1]
        R.append(rn)
        h = [a+b for a, b in zip(h, rn)]
        assert h == h[::-1] and h[0] == factorial(n-1)
        if n < 81 and n != 8:
            continue
        g = []
        for i in range(d//2 + 1):
            v = h[i]
            g.append(v)
            for j, w in enumerate(choose[d-2*i]):
                h[i+j] -= v*w
        assert not any(h) and all(v > 0 for v in g)
        yield n, g

# Enclose each coefficient between two integers divided by 2**p.
# A successful run proves the signs of the exact rational Sturm chain.
# Only positive rescalings are allowed; insufficient precision is not a failure of real-rootedness.
def positive_sturm(g, p):
    S = 1 << p
    mask = S - 1
    def monic(v):
        den = v[0]
        return ([(z << p)//den for z in v],
                [((z << p)+den-1)//den for z in v])
    a = g[::-1]
    d = len(a)-1
    al, au = monic(a)
    bl, bu = monic([(d-i)*v for i, v in enumerate(a[:-1])])
    while len(bl) > 1:
        # For monic consecutive terms A,B, -rem(A,B)=(t+s)B-A.
        sl, su = al[1]-bu[1], au[1]-bl[1]
        if sl <= 0:
            return False
        lo, hi = [], []
        for i in range(2, len(al)):
            l = ((sl*bl[i-1]) >> p) - au[i]
            u = ((su*bu[i-1]+mask) >> p) - al[i]
            if i < len(bl):
                l += bl[i]
                u += bu[i]
            if l <= 0:
                return False
            lo.append(l)
            hi.append(u)
        # lo[0]>0 certifies the degree and that making the term monic
        # preserves its Sturm sign. Bound its reciprocal only once.
        j = hi[0].bit_length()
        num = 1 << (p+j)
        il, iu = num//hi[0], (num+lo[0]-1)//lo[0]
        bias = (1 << j)-1
        al, au = bl, bu
        bl = [S] + [(z*il) >> j for z in lo[1:]]
        bu = [S] + [(z*iu+bias) >> j for z in hi[1:]]
    return True  # Nonzero constant reached: gcd(G,G')=1.

start = monotonic()
last = None
max_precision = 0
for n, g in gamma_rows():
    if n == 8:
        assert g == [5040, 147518, 416724, 85680] and positive_sturm(g, 128)
        continue
    for p in (8*n+128, 16*n+256, 32*n+512):
        if positive_sturm(g, p):
            break
    else:
        print("INCONCLUSIVE; use full integer PRS on n =", n, "G ascending =", g, flush=True)
        break
    d = len(g)-1
    assert d == (n-2)//2
    last = (n, d, g)
    max_precision = max(max_precision, p)
    if n == 81 or n % 20 == 0:
        print("n, deg Q, V(-inf), V(0), elapsed:", n, d, d, 0,
              round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 225:
        break
if last is not None:
    n, d, g = last
    print("Every integer n from 81 through", n,
          "has (deg G, deg Q, V(-inf), V(0))=(m,m,m,0), m=floor((n-2)/2).")
    print("Last n, leading coefficient of G:", n, g[-1])
    print("Maximum dyadic precision used (bits):", max_precision)
```
