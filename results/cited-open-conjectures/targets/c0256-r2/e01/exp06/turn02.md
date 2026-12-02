```python
from math import gcd

def pack(T):
    return sorted(f*s for f in (1, 6, 8)
                  for s in range(1, T//f + 1) if gcd(s, 6) == 1)

def coprime6(x):
    q, r = divmod(x, 6)
    return 2*q + (r >= 1) + (r >= 5)

for n in range(1, 25):
    N = 1 << n
    a = N//3 + 1
    m = N - 2*a + 1                         # middle interval [a,N-a]
    k = 7*N//24 + 1                         # minimum number of starts
    h = m-k                                  # maximum number of holes
    if h < 0:
        print(N, "not enough middle points")
        continue
    # Reflect the ux coordinate if necessary, so a <= u <= N/2.
    # Forbidden difference d=N-2u gives m-d edges, each incident to
    # a hole, and maximum degree 2. Thus d >= m-2h >= m/2.
    # Now the edges are disjoint, so d >= m-h = k.
    assert 4*h <= m
    umax = (N-k)//2
    T = (N-umax-a)//3
    c = sum(coprime6(T//f) for f in (1, 6, 8))
    if n <= 12:
        tt = pack(T)
        assert len(tt) == c
        assert len({j*t for t in tt for j in (1,2,3)}) == 3*c
        for u in range(a | 1, umax+1, 2):
            assert all(a <= N-u-j*t <= N-a for t in tt for j in (1,2,3))
    window = 5*N//16 + 1 <= (N-1)//3
    print(f"N={N} odd_window={window} holes<={h} u<={umax} T={T} "
          f"disjoint_triples={c} excess={c-h}")
    if N == 128:
        print("N=128 packed t:", tt)

# Check the coefficients of a uniform large-N certificate with rational arithmetic.
from fractions import Fraction as F
# coprime6(x) counts positive coprime integers <= x for real x.
# On [6q+r,6q+r+1), the deficit x/3 - coprime6(floor(x)) is <= 2/3.
assert max(F(r+1,3)-coprime6(r) for r in range(6)) == F(2,3)
slope = sum(F(1,3*f) for f in (1,6,8))
# a <= N/3+1 and umax <= 17N/48 imply T >= 5N/48-4/3.
# m <= (N+1)/3 implies h <= N/24+1/3.
gain = slope*F(5,48)-F(1,24)
loss = slope*F(4,3)+2+F(1,3)
print("uniform packing surplus >=", gain, "* N -", loss,
      "; positive for N >", loss/gain)
assert gain > 0 and gain*1024 > loss
```
