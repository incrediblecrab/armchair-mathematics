```python
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np

def arr(xs):
    return np.array(list(xs), dtype=object)

def mul(x, y):
    return np.convolve(x, y)

def power(x, n):
    y = arr([1])
    for _ in range(n):
        y = mul(y, x)
    return y

def parts(n, lo=1):
    if n == 0:
        yield ()
    for j in range(lo, n + 1):
        for rest in parts(n-j, j):
            yield (j,) + rest

def simplex(k, p):
    return comb(k+p, p) if k >= 0 else 0

def det1(p):
    return arr((-1)**i * comb(p,i) for i in range(p+1))

def stretch(x, ell):
    y = arr([0] * ((len(x)-1)*ell+1))
    y[::ell] = x
    return y

# After averaging the six rotations on one cycle, its contribution is
# J(k)(1+x^2)(1-x)^(d-2) + W(k)(1-x)^d, x=t^ell.
# J and W are shifted simplex counts. Extract the ordinary numerator for
# each product of counts before multiplying by the positive cycle factors.
def experiment(n, r, q):
    d = 2*r+2
    D = n*d
    def JW(k):
        return (simplex(k,d-2)+(q-1)*simplex(k-r,d-2),
                simplex(k-1,d)+(q-1)*simplex(k-r-1,d))
    @lru_cache(None)
    def core(j,w):
        p = j*(d-2)+w*d
        vals = arr(J**j * W**w for J,W in map(JW,range(p+r+4)))
        h = mul(det1(p+1), vals)[:len(vals)]
        assert not any(h[p+1:]) and min(h) >= 0
        return np.trim_zeros(h, 'b')
    @lru_cache(None)
    def factor(ell, use_w):
        v = power(arr([1]*ell), d if use_w else d-2)
        return v if use_w else mul(v,stretch(arr([1,0,1]),ell))
    ordinary_top = (n-1)*d+2
    new_top = ordinary_top+r
    by_perm = {}
    for part in parts(n):
        h = arr([0]*(D+2))
        for mask in product((0,1), repeat=len(part)):
            w = sum(mask)
            v = core(len(mask)-w,w)
            for ell, use_w in zip(part, mask):
                v = mul(v, factor(ell, use_w))
            h[:len(v)] += v
        assert min(h[:new_top+1]) > 0 and not any(h[new_top+1:])
        by_perm[part] = h
    return by_perm

def direct72(q):
    d = 10
    total = arr([0]*22)
    for swap, a, b in product((0,1),range(6),range(6)):
        cycles = [(1,a),(1,b)] if not swap else [(2,(a+b)%6)]
        det = arr([1,-1])
        vals = arr([1]*22)
        for ell, rot in cycles:
            tr = (2,1,-1,-2,-1,1)[rot]
            det = mul(det, stretch(mul(det1(8),arr([1,-tr,1])),ell))
            def fixed(k):
                if rot:
                    return simplex(k,8)
                return simplex(k,d)+4*simplex(k-1,d)+simplex(k-2,d)
            vals *= arr(fixed(k)+(q-1)*fixed(k-4) for k in range(22))
        total += mul(det,vals)[:22]
    return total

for n,r,q in [(2,4,2),(2,4,3),(3,5,2),(5,12,2),(7,4,2),(8,4,7)]:
    by_perm = experiment(n,r,q)
    if (n,r) == (2,4):
        stay, swap = by_perm[(1,1)], by_perm[(2,)]
        assert all(direct72(q) == 36*(stay+swap))
        print("q =",q,"m=13,14,15,16: conditional rotation averages")
        print("  no swap:", list(stay[13:17]), " swap:", list(swap[13:17]))
    print((n,r,q), "all",len(by_perm),"permutation types individually positive in degrees 0..",
          (n-1)*(2*r+2)+2+r, flush=True)
```
