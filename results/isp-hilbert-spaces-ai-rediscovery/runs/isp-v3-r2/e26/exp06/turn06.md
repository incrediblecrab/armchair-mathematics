```python
from fractions import Fraction as F
from math import comb

# For arbitrary diagonal 1 <= D <= 2 the low/high flag pins reduce
# to these two undistorted path Rayleigh quotients. Check them exactly
# at the smallest admissible compression and at larger sizes.
def path(x):
    return [l+r for l, r in zip([0]+x[:-1], x[1:]+[0])]

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

def pin_data(n, m, sign):
    x = [1]+[0]*(n-1)
    for _ in range(m):
        x = [2*v+sign*w for v,w in zip(x,path(x))]
    h = dot(x,x)
    q = F(2*h+dot(x,path(x)),4*h)
    return h, q

for m in range(24):
    for n in (m+1, m+2, 2*m+7):
        a, low = pin_data(n,m,-1)
        b, high = pin_data(n,m,1)
        assert a == b == comb(4*m+2,2*m+1)//(2*m+2)
        assert low == 1-high == F(3,4*m+6)
m = 11
low = pin_data(m+1,m,-1)[1]
print("m=11, kappa<=2: certified pin >=", 1-2*4*low,
      "on the first", m+1, "coordinates")

# Integrated error of a degree-d banded approximation of a spectral
# cutoff: F_t(s)=Pr[Bin(d,s)/d <= t]. The grid below includes every
# jump of both F_t(s) and 1_{s<=t}, so both integrals are exact.
for d in (1, 4, 9, 16, 25):
    for s in (F(0),F(1,9),F(3,7),F(1,2),F(11,12),F(1)):
        atoms = [(F(k,d),comb(d,k)*s**k*(1-s)**(d-k)) for k in range(d+1)]
        cuts = sorted({s}|{v for v,p in atoms})
        l1 = l2sq = 0
        for lo,hi in zip(cuts,cuts[1:]):
            err = abs(sum(p for v,p in atoms if v<=lo)-int(s<=lo))
            l1 += (hi-lo)*err
            l2sq += (hi-lo)*err**2
        assert l1 == sum(p*abs(v-s) for v,p in atoms)
        assert l2sq <= l1 and l1*l1 <= s*(1-s)/d
print("Bernstein cutoff: squared L2 error <= L1 error <= 1/(2 sqrt(d))")
```
