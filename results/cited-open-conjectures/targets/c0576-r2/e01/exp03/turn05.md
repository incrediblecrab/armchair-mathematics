```python
from math import comb, lcm
from sympy import QQ
from sympy.polys.rings import ring
import numpy as np

R,X,Y,T = ring("X,Y,T", QQ)
half = QQ(1,2)

# A leaf certificate is a polynomial with all Bernstein coefficients
# nonnegative on that box. Distinct polynomials may certify distinct leaves.
def cover(ps):
    ds = tuple(max(i[a] for p in ps for i in p.to_dict()) for a in range(3))
    shape = tuple(d+1 for d in ds)
    A = np.zeros(shape+(len(ps),), dtype=object)
    for j,p in enumerate(ps):
        den = lcm(*(int(z.denominator) for z in p.to_dict().values()))
        for i,z in p.to_dict().items():
            A[i+(j,)] = int(z*den)
    for a,d in enumerate(ds):
        den = lcm(*(comb(d,i) for i in range(d+1)))
        M = np.array([[comb(j,i)*(den//comb(d,i)) if i<=j else 0
                       for i in range(d+1)] for j in range(d+1)],dtype=object)
        A = np.moveaxis(np.tensordot(M,A,axes=([1],[a])),0,a)
    axes = [a for a in range(3) if ds[a]]
    todo = [(A,0)]
    counts,maxdepth = [0]*len(ps),0
    while todo:
        A,h = todo.pop()
        maxdepth = max(maxdepth,h)
        for j in range(len(ps)):
            if A[...,j].min()>=0:
                counts[j]+=1
                break
        else:
            if h>=30 or sum(counts)>30000:
                return "unresolved",ds,counts,h
            a = axes[h%len(axes)]
            v = np.moveaxis(A,a,0)
            d = len(v)-1
            L,H = np.empty_like(v),np.empty_like(v)
            for i in range(d+1):
                L[i],H[d-i]=v[0]*2**(d-i),v[-1]*2**(d-i)
                v = v[1:]+v[:-1]
            todo.extend((np.moveaxis(child,0,a),h+1) for child in (L,H))
    return "certified",ds,counts,maxdepth

# Aim to dispense with the two-weight assumption on planes also at q=2,3.
for q in (2,3):
    s,m,n = q*q+1,q+1,q*(q+1)
    N = s*m
    x = QQ(q-1,q)*X
    k = x*T
    l = 1+q*x
    G = s+q*x-m*l
    U = l+G
    t = l+G*Y*QQ(1,m)                 # mean normalized plane weight
    W1,W2,W3 = 1+n*x,1+n*x**2,1+n*x**3
    V0 = s**3-3*s*s*W2-2*q*s*W3
    def f0(c):
        return 3*s*(-2*s+W2+(s-m*c)*W1)+k*(11*s-2*N*c+(2*q-3)*s*W1)-6*k*k
    def F(c):
        return V0+N*(3*c*W2-c**3)+k*(f0(c)+3*N*c**2)
    # First lower bound: S=6Q/u^3 via a chord of the concave plane cubics.
    # Second: f+3Vnorm/(U+2l) via (U-c)(c-l)^2>=0. Third: f via Jensen.
    chord = (m-Y)*F(l)+Y*F(U)
    mixed = (U+2*l)*f0(t)+3*(V0+N*((3*W2+2*l*U+l*l)*t-l*l*U))
    jensen = f0(t)+3*N*t*t
    print("q",q,"arbitrary planes, mean constraints only:",
          cover([chord,mixed,jensen]),flush=True)
    if q!=2:
        continue
    # z_P=(c_P-l)/G (G=0 is the uniform endpoint). sum z_P<=s.
    # For planes with different contained spread lines, z_P+z_P'<=1.
    # The loss F(l)-F(l+G*z) is z*rate(z), with rate increasing.
    A=N*G*(3*l*l-3*W2-k*(6*l-3*W1-2*k))
    B=3*N*G**2*(l-k)
    C=N*G**3
    def rate(z): return A+B*z+C*z*z
    assert F(l)-F(l+G*Y)==Y*rate(Y)
    print("q=2, max z<=1/2:",cover([N*F(l)-s*rate(half)]),flush=True)
    h=(1+Y)*half
    # At most m planes in the maximum's spread block can have z>1-h.
    # Total loss <= block mass*(rate(h)-rate(1-h)) + total mass*rate(1-h).
    p=N*F(l)-m*h*rate(h)-(s-m*h)*rate(1-h)
    p2=N*F(l)-m*h*rate(h)-(N-m)*(1-h)*rate(1-h)
    print("q=2, max z>=1/2:",cover([p,p2]),flush=True)

print("finite split-family totals: tested,big,negative",sum((7259065,1114747,358610,156144,48955)),
      sum((7257889,1114375,358410,156018,48887)),0)
```
