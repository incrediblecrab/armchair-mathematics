```python
# The supplied all-k result explicitly covers sizes 10--13. Of the 15
# pruned inputs at sizes 9 and 12, just one lands at size 9 with k > 10.
from collections import defaultdict
from functools import cache
from itertools import permutations
from math import comb, prod
from sympy import ZZ
from sympy.polys.rings import ring

R, t = ring("t", ZZ)
a, b, k = 3, 1, 11  # complement of (5,7,11)
p = 3*a-b
roots = sorted(set(permutations((1, 0, -1))))

@cache
def G(n, r):
    if r < 0 or r > n:
        return R.zero
    if r == 0 or r == n:
        return R.one
    return G(n-1, r-1) + t**r * G(n-1, r)

# Ordinary Z[t] arithmetic, with no integer packing or interpolation.
K = {0: R.one}
for h in range(k):
    new = defaultdict(lambda: R.zero)
    for r, v in K.items():
        new[r] += (1 + t**(2*h))*v
        new[r-1] -= t**h*v
        new[r+1] -= t**h*v
    K = dict(new)

@cache
def kernel(r, s):
    return sum((K[r-d]*K[s-d]*K[d]
                for d in range(max(-k,r-k,s-k), min(k,r+k,s+k)+1)), R.zero)

def moment(e):
    assert sum(e) == 0
    return kernel(e[0], -e[2])

def shift(e, h):
    return tuple(x+y for x,y in zip(e,h))

def times_T(e):
    return sum((moment(shift(e,h)) for h in roots), R.zero)

Y = defaultdict(lambda: R.zero)
for i in range(b,p+1):
    for j in range(b+1):
        for u in range(j,i+1):
            Y[u-a,i+j-u-a,2*a-i-j] += G(p-b,i-b)*G(b,j)*G(i-j,u-j)

m0 = moment((0,0,0))
mt = times_T((0,0,0))
mtt = sum((times_T(h) for h in roots), R.zero)
my = sum((v*moment(e) for e,v in Y.items()), R.zero)
myt = sum((v*times_T(e) for e,v in Y.items()), R.zero)
rows = (3,)*(a-1) + (2,1)
H = prod((sum((t**d for d in range(k*(w-j)+sum(v>=j for v in rows[i+1:])+1)), R.zero)
          for i,w in enumerate(rows) for j in range(1,w+1)), start=R.one)
den = mtt*m0-mt**2
num = H*(myt*m0-my*mt)
C, rem = divmod(num, den)
assert not rem and C*den == num
U = k*(3*a-2)+comb(p,2)+comb(b,2)
assert C.degree() <= U
coeff = [int(C.get((d,),0)) for d in range(U+1)]
lo = next(d for d,c in enumerate(coeff) if c)
hi = max(d for d,c in enumerate(coeff) if c)
mid = (lo+hi)//2
print("tuple", (a,b,k), "support", (lo,hi), "ends", (coeff[lo],coeff[hi]),
      "degrees",len(coeff),"positive",sum(c>0 for c in coeff),
      "zero",coeff.count(0),"negatives",[(d,c) for d,c in enumerate(coeff) if c<0],
      "midpoint", (mid,coeff[mid]), "C(1)",sum(coeff))
```
