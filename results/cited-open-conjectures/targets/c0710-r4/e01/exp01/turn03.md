```python
from itertools import combinations
from math import gcd, isqrt
import numpy as np
from sympy import primerange

# Settle omega(D)=3 for *all* prime powers, seeking even a gap <= 9.
# Write D=uvw with u<v<w the three exact prime-power factors.
def B(m):
    b = 3*m - 1 - m%2
    return 1 + (b*b-1)//24

cap = 9
assert B(8)-1 == 22
# Modulo 2vw there are at most four residues for any unit root class.
# Hence z-r >= 2vw*floor((m-1)/4). For 5<=m<=8, gap<=9 implies
# (2vw)^2 < z^2-r^2 <= 24uvw*(22+9), so vw < 186u and w < 186.
cut = 6*(B(8)-1+cap)

# For m>=9 put t=floor((m-1)/8). Modulo 2D there are eight residues,
# so z-r>=2Dt. Since b_m<3m and m<=16t, gap>(D-576)*t^2/6.
# Thus D>=630 is excluded. For m>=17, t>=2 and m<=12t instead:
# gap>(D-324)*t^2/6>9 even at the smallest possible D, 5*7*11.
large = 576+6*cap
assert (5*7*11-324)*4 > 6*cap
# D<630 implies vw/u=D/u^2<186, so those exceptions are in the same list.
assert large < cut*5**2

powers = []
for p in primerange(5, cut):
    x = p
    while x < cut:
        powers.append((x,p))
        x *= p
powers.sort()

total = roots_tested = close_blocks = 0
close_D = set()
best = None
winners = []
for (u,p), (v,s), (w,t) in combinations(powers,3):
    if len({p,s,t}) != 3 or v*w >= cut*u:
        continue
    D = u*v*w
    q = 24*D
    total += 1
    ms = range(5, 17 if D < large else 9)
    # From (z-r)(z+r)<=q*(B(m)-1+cap), this bounds z, independently
    # of the starting period. Thus no root outside the scan can qualify.
    xmax = max(12*u*(B(m)-1+cap)//((m-1)//4) for m in ms)
    x = np.arange(1,xmax+1,dtype=np.int64)
    x = x[(x%2!=0)&(x%3!=0)&(x%p!=0)&(x%s!=0)&(x%t!=0)]
    roots_tested += len(x)
    a = x*x%q
    order = a.argsort(kind="stable")
    x,a = x[order],a[order]
    for m in ms:
        d = m-1
        ix = np.flatnonzero(a[:-d] == a[d:])
        if not len(ix):
            continue
        r,z = x[ix],x[ix+d]
        gaps = (z*z-r*r)//q-(B(m)-1)
        for i in np.flatnonzero(gaps<=cap):
            close_blocks += 1
            close_D.add(D)
            g,rr,zz = int(gaps[i]),int(r[i]),int(z[i])
            witness = (D,m,rr,zz)
            if best is None or g < best:
                best,winners = g,[witness]
            elif g == best:
                winners.append(witness)

print("omega=3 residual moduli, roots scanned, blocks and moduli within gap 9:",
      total,roots_tested,close_blocks,len(close_D))
print("global minimum gap, number of minimizers:",best,len(winners))
print("minimizers (D,m,first_root,last_root), first 20:",winners[:20])
if best is not None:
    D,m,r,z = winners[0]
    q,a = 24*D,r*r
    L = 1+(z*z-a)//q
    N = B(m)-1 if best<0 else L
    def hits(q,a):
        return [(n,isqrt(a+n*q)) for n in range(N)
                if isqrt(a+n*q)**2 == a+n*q]
    candidate,benchmark = hits(q,a),hits(24,1)
    assert L-B(m)==best and len(candidate)>=m
    if best<0:
        assert len(benchmark)==m-1
    print("direct check:",dict(N=N,q=q,a=a,L=L,B=B(m),
                               candidate=candidate,benchmark=benchmark))
```
