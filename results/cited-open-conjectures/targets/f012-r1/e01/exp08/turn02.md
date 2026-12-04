```python
from math import comb
from fractions import Fraction
from itertools import product
from functools import cache

# Cycle-index recurrence: n*Z_n = sum_{ell=1}^n w_ell Z_{n-ell}.
# Keep the zero-residue terms for the two signs separate from the
# nonzero-residue term, which occurs only for positive sign.
R = 32
N = 2*R
H = [[0]*(2*r+1) for r in range(R+1)]
for k in range(N+1):
    for mode in ("plus-zero", "minus-zero", "plus-nonzero"):
        Z = [[1]]
        for r in range(1, R+1):
            s = [0]*(min(2*r, N-k)+1)
            for ell in range(1, r+1):
                if mode == "plus-nonzero":
                    a, b = k*k, -2*k*k
                else:
                    c = k*(k+1) if mode == "plus-zero" or ell % 2 == 0 else 0
                    a, b = c+1, -2*c
                for j, v in enumerate(Z[r-ell]):
                    s[j] += a*v
                    if j+ell < len(s):
                        s[j+ell] += b*v
                    if j+2*ell < len(s):
                        s[j+2*ell] += a*v
            assert all(x % r == 0 for x in s)
            Z.append([x//r for x in s])
            weight = (k+1)*(2 if mode == "plus-nonzero" else 1)
            for j, v in enumerate(Z[-1][:max(0, 2*r-k+1)]):
                for i, d in enumerate((1, -2, 1)):
                    if k+j+i <= 2*r:
                        H[r][k+j+i] += weight*d*v
for r in range(1, R+1):
    assert all(x % 2 == 0 for x in H[r])
    H[r] = [x//2 for x in H[r]]
    h = r//2
    # Binomial-basis expansion of the penultimate multiplicity from k=2,3.
    predicted = sum(c*comb(r,j) for j,c in enumerate((0,4,46,122,155,118,57,16,2)))
    predicted += 2*h + 3*comb(h,2) + comb(h,3)
    assert H[r][-2] == predicted
assert H[5] == [1,24,762,11468,74640,211136,260882,139164,30844,2600,68]
print("ranks, degrees tested, nonpositive entries:",
      (1,R), sum(len(row) for row in H[1:]),
      [(r,m,x) for r in range(1,R+1) for m,x in enumerate(H[r]) if x<=0])
print("r=32 first, penultimate, top positive-degree multiplicities:",
      H[R][1], H[R][-2], H[R][-1])

# A possible all-r certificate: on the invariant facet H^r x {0}, the
# sector-shuffle triangulation is a cone from zero. In (lambda L)^r its
# boundary fan is smooth. Compute the top power of the invariant divisor
# with value 1 on every ray by exact maximal-cone localization.
v = [(1,0)]
for j in range(5):
    x,y = v[-1]
    v.append((x-y,x))
def det(a,b):
    return a[0]*b[1]-a[1]*b[0]
@cache
def shuffles(left):
    if not any(left):
        return [()]
    return [(i,)+w for i,n in enumerate(left) if n
            for w in shuffles(left[:i]+(n-1,)+left[i+1:])]
for r in (1,2,3):
    n = 2*r
    power = Fraction()
    cones = 0
    for sectors in product(range(6), repeat=r):
        coords = []
        for i,j in enumerate(sectors):
            p,q = v[j],v[(j+1)%6]
            step = (q[0]-p[0],q[1]-p[1])
            y = (10**i,3*10**i)
            assert det(p,step) == 1
            coords.append((det(y,step),det(p,y)))
        for w in shuffles((2,)*r):
            used = [0]*r
            c = []
            for i in w:
                c.append(coords[i][used[i]])
                used[i] += 1
            denominator = c[-1]
            for a,b in zip(c,c[1:]):
                denominator *= a-b
            power += Fraction(c[0]**n, denominator)
            cones += 1
    print("r, maximal cones, invariant divisor top power:", r, cones, power)
    assert power == 6**r
```
