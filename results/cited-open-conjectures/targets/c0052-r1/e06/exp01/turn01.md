```python
import sympy as sp
from itertools import product

x, y, z, s = sp.symbols("x y z s")
a = (x, y, z)
b = (y*z, z*x, x*y)
c = (x*(y*y+z*z), y*(z*z+x*x), z*(x*x+y*y))
X, Y, Z = V = sp.symbols("X Y Z")
sub = dict(zip(V, (x*x, y*y, z*z)))
def D(f):
    return sum(sp.diff(f, v) for v in V)
def L(p, f):
    return f+2*X*D(f) if p == 0 else (Y+Z)*f+2*Y*Z*D(f)

# Quadratic jets suffice for an identity of operators of order <= 2.
for p, pref in enumerate((x, y*z)):
    for i, j, k in product(range(3), repeat=3):
        if i+j+k > 2:
            continue
        H = X**i*Y**j*Z**k
        F = pref*H.subs(sub)
        twice_B2 = 2*sum(c[t]*sp.diff(F,a[t]) for t in range(3)) + sum(
            b[t]*b[r]*sp.diff(F,a[t],a[r]) for t,r in product(range(3),repeat=2))
        rhs = L(1-p,L(p,H)) + (Y+Z if p==0 else 2*X+Y+Z)*H + 2*sum(
            v*(X+Y+Z-v)*sp.diff(H,v) for v in V)
        assert sp.expand(twice_B2-pref*rhs.subs(sub)) == 0
print("Second-order insertion identity: both parities, all quadratic jets.", flush=True)

# w=0, k factors at each mean -1/2,+1/2. At either mean the variance
# interval is [1/4,3/4]: adjacent-offset mixture vs extreme-offset mixture.
# The critical point s=0 of the two-factor product is also a zero of XYZ.
# Unequal endpoint variances break the cancellation there.
q = sp.Poly(s*s-sp.Rational(1,4),s)
P = lambda f: sp.Poly(f,s,domain=sp.QQ)
u = P(s)
one = P(1)
def corners(k,p):
    A = u*(u*u-1)
    b1 = 2*u*u+3*(u*u-1) if p==0 else 6*u*u+(u*u-1)
    b0 = (2+3*p+4*k)*u
    out = []
    for lo,hi in product((sp.Rational(1,4),sp.Rational(3,4)),repeat=2):
        vterm = lo*(u+sp.Rational(1,2))+hi*(u-sp.Rational(1,2))
        # T_p(q^k) with common q^(k-2) removed for k>=2.
        f = b0*q*q + k*b1*q*q.diff() + 2*A*k*(
            (k-1)*q.diff()**2+q*q.diff().diff()) - k*vterm*q
        if k==1:
            f = f.exquo(q)
        out.append(f.clear_denoms(convert=True)[1].primitive()[1])
    return out

def endpoint_check(polys):
    iso = sp.polys.polytools.intervals([f.as_expr() for f in polys])
    ranks = [[] for _ in polys]
    for rank, (_, mults) in enumerate(iso):
        for j,m in mults.items():
            ranks[j].extend([rank]*m)
    nr = [len(v) for v in ranks]
    if any(n != f.degree() for n,f in zip(nr,polys)):
        return "nonreal endpoint", nr
    for j in range(polys[0].degree()-1):
        if max(v[j] for v in ranks)>min(v[j+1] for v in ranks):
            return "no common interlacer", nr
    return "common interlacer", nr

for p in (0,1):
    previous = None
    for k in list(range(1,101))+[128,256,512,1024,4096,16384]:
        fs = corners(k,p)
        status,nr = endpoint_check(fs)
        if status != previous:
            print("parity",("even","odd")[p],"k",k,status,"real counts",nr,flush=True)
            previous = status
        if status == "nonreal endpoint":
            j = next(j for j,f in enumerate(fs) if nr[j]<f.degree())
            f = fs[j]
            sf = f.sqf_part()
            st = sf.sturm()
            def variation(sign):
                signs = [sp.sign(g.LC())*sign**g.degree() for g in st]
                return sum(a!=b for a,b in zip(signs,signs[1:]))
            print("variance corner",list(product(("1/4","3/4"),repeat=2))[j],
                  "removed (s^2-1/4) exponent",max(k-2,0),
                  "primitive residual",f.all_coeffs(),"squarefree degree",sf.degree(),
                  "Sturm variations",tuple(variation(t) for t in (-1,1)),flush=True)
            break
```
