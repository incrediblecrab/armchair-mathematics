```python
from fractions import Fraction as F
from collections import Counter
import numpy as np
from scipy.optimize import minimize

def gate(x):
    z = x & 1
    a = [(x >> (1 + 3*j)) & 7 for j in range(3)]
    hit = any(a[j] == 7*(1-z) and a[(j+1)%3] not in (0,7) for j in range(3))
    return (-1)**(z + hit)

W = np.array([gate(x) for x in range(1024)], dtype=np.int64)
for i in range(10):
    r = W.reshape(-1, 2, 1 << i)
    a, b = r[:,0].copy(), r[:,1].copy()
    r[:,0], r[:,1] = a+b, a-b
assert all(W % 64 == 0)
W //= 64
supp = set(map(int,np.flatnonzero(W)))
def block(j,u):
    return (u << (1+3*j)) ^ (u.bit_count() % 2)
flats = [{1 ^ block(j,u) ^ block((j+1)%3,v)
          for u in range(8) for v in (0,3,5,6)} for j in range(3)]
assert all(len(Q) == 32 for Q in flats) and set.union(*flats) == supp
print("Three affine 5-flats, sizes and overlaps:",
      [len(Q) for Q in flats], [len(flats[j]&flats[(j+1)%3]) for j in range(3)])
print("Away from the common point, largest singleton numerator:",
      max(abs(W[x]) for x in supp if x != 1))

# Over the FULL affine orbit: any nonconstant heavy coordinate on one of
# the flats extends to five coordinate projections independent on that flat.
# Thus there is a supported mask of cost >= 4+t^2, t=max active heavy weight.
# If a contributing coordinate is constant on all flats it must be 1
# everywhere (the flats share a point), so no other singleton contributes.
for heavy_center in (False,True):
    A,B = (24,10) if heavy_center else (28,6)
    print("full-orbit two-heavy squared upper bound", heavy_center,
          (F(A*A,4)+B*B)/256)

# Separately, seek rational support-mixture certificates for completely
# unrestricted weights on the retained single shears. Maximal supports
# after projection onto the active coordinates suffice.
bits = 1 << np.arange(10)
X = np.arange(1024)
for i,j in [(None,None),(0,1),(1,0),(1,2),(1,4),(1,7)]:
    phi = X if i is None else X ^ (((X >> i) & 1) << j)
    b = abs(W[phi[bits]])
    active = np.flatnonzero(b)
    mask = int(bits[active].sum())
    proj = {int(s)&mask for s in X[W[phi] != 0]}
    maximal = sorted(s for s in proj if not any(s!=u and s&u == s for u in proj))
    Q = np.array([[(s>>int(k))&1 for k in active] for s in maximal])
    c = (b[active]/16)**2
    def objective(p):
        return sum(c / np.maximum(p@Q,1e-14))
    def jac(p):
        return -Q@(c / np.maximum(p@Q,1e-14)**2)
    L = len(maximal)
    res = minimize(objective, np.ones(L)/L, jac=jac,
                   bounds=[(0,1)]*L, constraints=[dict(type="eq",fun=lambda p:p.sum()-1)],
                   method="SLSQP",options=dict(ftol=1e-13,maxiter=300))
    assert res.success, res.message
    # Uniformly perturbing or rounding the mixture is safe; only the final
    # integer row multiplicities enter the Cauchy-Schwarz certificate.
    m = np.rint(res.x*10000).astype(int)
    marg = m@Q
    assert min(marg)>0
    exact = sum(F(int(b[k])**2*int(m.sum()),256*int(d))
                for k,d in zip(active,marg))
    assert exact < 1
    print("single shear, unrestricted weights",i,j,"active bits",len(active),
          "maximal projected rows",L,"certified squared bound",exact,float(exact))
```
