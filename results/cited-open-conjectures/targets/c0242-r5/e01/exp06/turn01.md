```python
from itertools import combinations_with_replacement
from math import comb, prod
import numpy as np

R, M0, S = 160, 4097, 1 << 43
M1 = R * (R - 1)
ms = np.arange(M0, M1 + 1, dtype=np.int64)
L = np.empty((R + 1, len(ms)), dtype=np.int64)
L[0] = S
assert 4 * R**2 * S < 2**63 and M1 * S < 2**63
for j in range(R):
    L[j + 1] = L[j] * (ms - j) // (ms + j + 1)
# By induction, 0 <= S*B_j/B_0 - L[j] <= j.

def exact_weights(m, radii):
    a, b, c, d, e = radii
    w = prod(range(m + a + 1, m + e + 1))
    out = [w]
    for j in range(a, e):
        w, rem = divmod(w * (m - j), m + j + 1)
        assert rem == 0
        if j + 1 in (b, c, d, e):
            out.append(w)
    return out

fallbacks = 0
def hsign(m, a, b, c, d, e):
    global fallbacks
    i, aa = m - M0, a*a
    h = ((d*d-aa)*L[d, i] + (e*e-aa)*L[e, i]
         - (b*b-aa)*L[b, i] - (c*c-aa)*L[c, i])
    sign = np.sign(h)
    for k in np.flatnonzero(np.abs(h) <= 4*e**3):
        fallbacks += 1
        r = (int(a[k]), int(b[k]), int(c[k]), d, e)
        mk = int(m if np.ndim(m) == 0 else m[k])
        w = exact_weights(mk, r)
        v = sum(s*(j*j-r[0]**2)*x for s,j,x in zip((1,-1,-1,1,1), r, w))
        sign[k] = (v > 0) - (v < 0)
    return sign

hits = []
def check_zero(m, radii):
    signs = (1, -1, -1, 1, 1)
    w = exact_weights(m, radii)
    A = sum(s*x for s,x in zip(signs, w))
    T = sum(s*j*j*x for s,j,x in zip(signs, radii, w))
    assert T == radii[0]**2*A
    if A == 0:
        terms = [(k, (-1)**k * comb(2*m,k)) for j in radii for k in (m-j,m+j)]
        moments = tuple(sum(v*k**p for k,v in terms) for p in range(4))
        assert moments == (0,0,0,0)
        hits.append((2*m, radii, moments))
        print("CERTIFICATE:", hits[-1], flush=True)

# For G_j=(j^2-a^2)B_j, G_{j+1}-G_j has the sign of
# m-j(j+1)+a^2. Thus H>0 at m>=e(e-1), a guaranteed upper bracket.
# Per band: tuples, H(M0)<0, integer H zeros, simultaneous zeros.
bands = {end: [0]*4 for end in (64,96,128,160)}
largest_crossing = None
for d in range(6, R, 2):
    t = (d-6)//2
    x,y,z = np.array(list(combinations_with_replacement(range(t+1),3)),
                     dtype=np.int64).T
    a,b,c = 2+2*x, 3+2*y, 5+2*z
    for e in range(d+2, R+1, 2):
        band = bands[next(end for end in bands if e <= end)]
        band[0] += len(a)
        if e*(e-1) <= M0:
            continue
        s = hsign(M0, a,b,c,d,e)
        before = len(hits)
        for k in np.flatnonzero(s == 0):
            check_zero(M0, (int(a[k]),int(b[k]),int(c[k]),d,e))
            band[2] += 1
        neg = s < 0
        band[1] += int(np.count_nonzero(neg))
        if np.any(neg):
            av,bv,cv = a[neg],b[neg],c[neg]
            lo = np.full(len(av), M0, dtype=np.int64)
            hi = np.full_like(lo, e*(e-1))
            while np.max(hi-lo) > 1:
                mid = (lo+hi)//2
                left = hsign(mid,av,bv,cv,d,e) >= 0
                hi = np.where(left,mid,hi)
                lo = np.where(left,lo,mid)
            s = hsign(hi,av,bv,cv,d,e)
            assert np.all(s >= 0)
            for k in np.flatnonzero(s == 0):
                check_zero(int(hi[k]), (int(av[k]),int(bv[k]),int(cv[k]),d,e))
                band[2] += 1
            k = int(np.argmax(hi))
            rec = (int(hi[k]), (int(av[k]),int(bv[k]),int(cv[k]),d,e))
            if largest_crossing is None or rec[0] > largest_crossing[0]:
                largest_crossing = rec
        band[3] += len(hits)-before

assert sum(v[0] for v in bands.values()) == comb(R//2+1,5)
print("e band upper endpoint: [tuples, negative starts, integer H zeros, simultaneous zeros]")
print(bands)
print("largest first nonnegative m and radii:", largest_crossing)
print("exact sign fallbacks:", fallbacks, "counterexamples:", hits)
```
