```python
import sympy as s
from math import factorial

# Inverse flux coordinates: r+iz = 1 + exp(h)*Z, r-iz = 1 + exp(h)*V.
# prev = (Z*V)/2 is the stream function. Retain all terms through degree N.
Z, V = s.symbols("Z V")
N = 3
def tr(f):
    return sum(c*Z**i*V**j for (i,j),c in s.Poly(f,Z,V).terms() if i+j <= N)
def mul(*fs):
    out = 1
    for f in fs:
        out = tr(out*f)
    return out
def inv(f):
    assert f.subs({Z:0,V:0}) == 1
    return sum(mul(*([1-f]*j)) for j in range(N+1))
def exp0(f):
    return sum(mul(*([f]*j))/factorial(j) for j in range(N+1))
def dz(f): return Z*s.diff(f,Z)
def dv(f): return V*s.diff(f,V)
def avg(f):
    return sum(c*(Z*V)**i for (i,j),c in s.Poly(f,Z,V).terms() if i==j)

b, pitch = s.Rational(1,2), -s.Rational(1,2)
def residuals(h):
    A,B = dz(h),dv(h)
    D = 1+A+B
    di = inv(D)
    r = 1 + mul(Z+V,exp0(h))/2
    ri = inv(r)
    F,G = 1-2*mul(A,di), 1-2*mul(B,di)
    # Delta(psi) via 4*partial_z partial_zbar in physical coordinates.
    lap = 2*mul(exp0(-2*h), mul(F,G) +
                mul(di,-mul(B,dz(F))+mul(1+A,dv(F))))
    psir = mul(exp0(-h),mul(V,F)+mul(Z,G))/2
    # Stokes fixes L=1+2*psi*S/pitch. D/Dpsi of this requires no division.
    S = avg(mul(1-mul(A-B,A-B),ri,di))
    L = 1 + mul(Z*V,S)/pitch
    Lprime = 2*(S+dz(S))/pitch
    twist = avg(mul(exp0(2*h),D,b*r-mul(L,ri)))-pitch
    gs = tr(lap-mul(psir,ri)-mul(b*mul(r,r)-L,Lprime))
    return twist,gs,L

h = s.Integer(0)
for n in range(1,N+1):
    twist,gs,_ = residuals(h)
    for i in range(n+1):
        j = n-i
        # Linearization: off diagonal -4*(i+1)*(j+1);
        # diagonal pitch*(2+i+j). Projection kills Lprime' off diagonal.
        c = (-s.Poly(twist,Z,V).coeff_monomial(Z**i*V**j)/(pitch*(2+n))
             if i == j else s.Poly(gs,Z,V).coeff_monomial(Z**i*V**j)/(4*(i+1)*(j+1)))
        h += c*Z**i*V**j
twist,gs,L = residuals(h)
print("inverse-radius log jet:",s.collect(h,Z))
print("angular momentum jet:",L)
print("twist residual:",twist,"full Grad-Shafranov residual:",gs)
assert tr(h-h.xreplace({Z:V,V:Z})) == 0
assert tr(twist) == tr(gs) == 0
```
