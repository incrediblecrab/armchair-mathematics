```python
from math import comb
from collections import Counter
import numpy as np
from sympy import Poly, symbols

# Let c_l(x) = binom(2l,l+x), E shift x by 1, and D = prod(1-E^d).
# A common root forces D c_m(r) = D c_{m-1}(r) = 0, since
# (m^2-x^2)c_m(x) = 2m(2m-1)c_{m-1}(x).
# Pascal twice then gives D(1-E)^2 c_{m-1}(r-1) = 0.
# Write D = (1-E)^4 U(E), where U has positive coefficients on [0,W-4].
# The two necessary zeros are therefore positive sums of fourth and sixth
# differences. At shifts i in [0,W-4] their respective signs are those of
# K_4(y,t^2) and K_6(y,t^2+2), with the SAME y=2r+2i+4, t^2=2m+2.
# Here K_d is the monic binary Krawtchouk polynomial.

def K(d, y, N):
    a, b = 1, y
    for j in range(1, d):
        a, b = b, y*b-j*(N-j+1)*a
    return b

# Independently verify the exact difference identity, including its normalization.
from math import factorial
for m in (23, 71):
    for d in (4, 6):
        N = 2*m-2+d
        for x in range(0, m-d):
            k = m-1+x+d
            v = sum((-1)**j*comb(d,j)*comb(2*m-2, m-1+x+j) for j in range(d+1))
            assert v*comb(N,d)*factorial(d) == comb(N,k)*K(d, 2*k-N, N)

# Enclose every positive root for EVERY t>=256, without rounding:
# substitute t=256+z and check all coefficient signs at each endpoint.
z = symbols("z")
t = 256+z
boxes = {4: [(74,75),(233,234)], 6: [(61,62),(188,190),(332,333)]}
for d, intervals in boxes.items():
    pairs = []
    for lo, hi in intervals:
        signs = []
        for v in (lo, hi):
            cs = Poly(100**d*K(d, v*t/100, t*t+d-4), z).all_coeffs()
            assert all(c.is_Integer for c in cs)
            sg = 1 if cs[-1] > 0 else -1
            assert all(sg*c >= 0 for c in cs)
            signs.append(sg)
        assert signs[0] == -signs[1]
        pairs.append(tuple(signs))
    # K_d is even. These d/2 disjoint sign changes exhaust its positive roots.
    print("order", d, "root intervals in units t/100", intervals, "endpoint signs", pairs)

gap = min(max(l-v, u-h, 0) for l,h in boxes[4] for u,v in boxes[6])
assert gap == 12
print("necessary strict bound: 2(W-4) > 12*t/100, t=2^(6u+2)")
print("minimum W at u=1,2,3:",
      [5+gap*(1 << (6*u+2))//200 for u in (1,2,3)])

# For W<=256 only u=1 remains. The fourth-difference root forces
# 2r+4 < 234*t/100. Test ALL remaining r, not just midpoint samples.
u, t, m, WMAX, p = 1, 256, 32767, 256, 1000003
R = (234*t-401)//200
assert 2*R+4 < 234*t/100 <= 2*(R+1)+4
X = R+WMAX
q = [1]
for x in range(X):
    q.append(q[-1]*(m-x)*pow(m+x+1,-1,p) % p)
q = np.array(q, dtype=np.int64)
b = np.vstack((q, q*np.arange(X+1, dtype=np.int64)**2 % p))
# Subtractions may be left unreduced until the final sum (only 16 terms).
counts, surviving_zero, surviving_both, exact = Counter(), [], [], []
def search(ds, w, a):
    if len(ds) == 4:
        counts[w] += 1
        roots = np.flatnonzero(a[0,1:R+1] % p == 0)+1
        for j in roots:
            r = int(j)
            surviving_zero.append((ds,r))
            if a[1,r] % p == 0:
                surviving_both.append((ds,r))
                ss = [0]
                for d in ds:
                    ss += [s+d for s in ss]
                c = [(-1)**s*comb(2*m,m+r+s) for s in ss]
                moments = [sum(v*(r+s)**j for v,s in zip(c,ss)) for j in (0,2)]
                if moments == [0,0]:
                    exact.append((2*m,r,ds,moments))
        return
    for d in range(w+1+w%2, WMAX-w+1, 2):
        if (w+d) << (3-len(ds)) > WMAX:
            break
        search(ds+(d,), w+d, a[:,:-d]-a[:,d:])
search((), 0, b)
print("u=1: all W<=", WMAX, "all r=1..", R, "stride tuples", sum(counts.values()),
      "radius/tuple tests", R*sum(counts.values()))
print("zeroth-moment residues zero:", len(surviving_zero), "examples", surviving_zero[:6])
print("both residues zero:", surviving_both, "exact hits:", exact)
```
