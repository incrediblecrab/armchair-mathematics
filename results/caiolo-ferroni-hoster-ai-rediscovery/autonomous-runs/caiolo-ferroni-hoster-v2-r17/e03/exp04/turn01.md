```python
from sympy.polys.rings import ring
from sympy import ZZ
import sympy as sp

R, q, m, n = ring("q,m,n", ZZ)
one, zero = R.one, R.zero

# Plane types: bottom, rational point, generic point, the two marked
# lines, other rational line, generic-rational line, mixed line, plane.
rk = [0, 1, 1, 2, 2, 2, 2, 2, 3]
rd = [0, 1, 0, 2, 2, 2, 1, 0, 3]  # dimension of rational vectors in span
lower = [
    {},
    {},
    {},
    {1:q+1, 2:m},
    {1:q+1, 2:n},
    {1:q+1},
    {1:one, 2:one},
    {2:2*one},
    {1:q*q+q+1, 2:m+n, 3:one, 4:one, 5:q*q+q-1,
     6:q*q*(m+n), 7:m*n},
]
for i, row in enumerate(lower):
    row[0] = row[i] = one

# Above the plane, a flat consists of its plane trace and rational
# lifts of a b-dimensional subspace of the 2-dimensional quotient.
# Inside a fixed upper flat, a lower c-space has [b choose c]_q
# choices of projection and q^(c*(rd_upper-rd_lower)) choices of lifts.
flags = {}
for i in range(len(rk)):
    for b in range(3):
        f = {0:one}
        for j, mult in lower[i].items():
            for c in range(b+1):
                k = rk[j]+c
                if k == 0 or (i,b) == (j,c):
                    continue
                count = mult * (q+1 if (b,c)==(2,1) else one)
                count *= q**(c*(rd[i]-rd[j]))
                for mask, v in flags[j,c].items():
                    key = mask | (1 << (k-1))
                    f[key] = f.get(key, zero) + count*v
        flags[i,b] = f

f = flags[8,2]
assert set(f) == set(range(16))
def beta(mask):
    return sum(((-1)**((mask ^ j).bit_count()) * f[j]
                for j in f if (j & mask)==j), zero)

A, B, C = beta(15), beta(14)+beta(13)+beta(11), beta(10)
Q, s = sp.symbols("q s")
def coeff(p, i, j):
    return sum((int(v)*Q**k for (k,a,b),v in p.items()
                if (a,b)==(i,j)), sp.S.Zero)

for p in f.values():
    assert all(max(i,j)<=1 for k,i,j in p)
    assert coeff(p,1,0) == coeff(p,0,1)
for ij in [(0,0),(1,0),(1,1)]:
    v = [coeff(p,*ij) for p in (A,B,C)]
    print("gamma coefficient", ij, [sp.factor(x) for x in v])
    ratio = sp.cancel(4*v[0]*v[2]/v[1]**2)
    print("  R at q=2,3,infinity:", ratio.subs(Q,2), ratio.subs(Q,3),
          sp.limit(ratio,Q,sp.oo))

def shifted_summary(p):
    groups = sorted({(i,j) for k,i,j in p})
    ans = []
    for i,j in groups:
        t = sp.Poly(coeff(p,i,j).subs(Q,s+2),s)
        cs = t.all_coeffs()
        ans.append(((i,j), t.degree(), min(cs), sum(v<0 for v in map(int,cs))))
    return ans

D = B**2 - 4*A*C
print("D: ((m degree,n degree), shifted q degree, min coefficient, #negative)")
print(shifted_summary(D))
print("-Gamma(-q):", shifted_summary(q*B-A-q*q*C))

for num, den in [(3,4),(2,3),(1,2),(4,9)]:
    p = num*B**2 - 4*den*A*C
    print("coefficient certificate R <=", sp.Rational(num,den),
          all(v>=0 for ij,d,v,k in shifted_summary(p)))

def specialize(p, q0, m0, n0):
    return sum(int(v)*q0**k*m0**i*n0**j for (k,i,j),v in p.items())

for q0,m0,n0 in [(2,0,0),(2,1,0),(2,0,1),(2,1,1),(2,2,3),(3,1,1)]:
    a,b,c = (specialize(p,q0,m0,n0) for p in (A,B,C))
    print("seed", (q0,m0,n0), "gamma", (a,b,c),
          "H*", (a,4*a+b,6*a+2*b+c,4*a+b,a), "D", b*b-4*a*c)
```
