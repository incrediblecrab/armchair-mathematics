```python
from fractions import Fraction
from shutil import which
import sympy as s

u = s.symbols("u", positive=True)
q = 2*u**2
a, b = q-1, q+1
h = q**2-q+1
S = q**2*(q**2+1)*a  # |Sz(q)|
degree = (q**2+1)*(q**3+1)*(q**6+1)
flags = b*degree

# Identify the five principal-series constituents and compute their
# degrees from the symmetrizing trace of the I_2(8) Hecke algebra.
# The parabolic idempotent is (1+T_s)/(1+q).
words = [()] + [tuple((i+j)%2 for j in range(l))
                for l in range(1,8) for i in (0,1)] + [(0,1)*4]
assert len(words)==16
def parameter(w):
    return q**(w.count(0)+2*w.count(1))
assert s.factor(sum(map(parameter,words))-flags)==0

def generic_degree(dim, trace):
    norm = s.factor(sum(trace(w)**2/parameter(w) for w in words))
    return s.factor(flags*dim/norm)
degrees = [("trivial",s.Integer(1)),
           ("s:q, t:-1",generic_degree(1,lambda w:q**w.count(0)*(-1)**w.count(1)))]
for j,ft in enumerate((4*u**3,0,-4*u**3),1):
    f = [2,ft]
    odd = [[q-1,(q-1)*ft+q*(q**2-1)],
           [q**2-1,(q**2-1)*ft+q**2*(q-1)]]
    for v in [f,*odd]:
        while len(v)<5:
            v.append(s.expand(ft*v[-1]-q**3*v[-2]))
    def trace(w):
        k, rem = divmod(len(w),2)
        return odd[w[0]][k] if rem else f[k]
    degrees.append((f"two-dimensional {j}",generic_degree(2,trace)))
assert s.factor(sum(d for _,d in degrees)-degree)==0
print("principal-series label | generic degree | degree at q=8")
for label,d in degrees: print(label,d,d.subs(u,2),sep=" | ")
print("sum at identity:",s.factor(degree),degree.subs(u,2))

# Expand the zero semisimple-part families into actual G-class
# families. C_G(s) for the nonregular zeros is Sz(q) times a torus.
# Sz(q) has one involution class and two order-four classes.
assert s.factor(1/S+1/q**2+2/(2*q)-q**4/S)==0
rows=[]
for e in (-1,1):
    t = q+1+2*e*u
    l = q**2+q+1+2*e*u*(q+1)
    n = u*(u+e)/2
    for name,c,M in [
        ("regular a*t",a*t, u*(u**2-1)*(u+e)/2),
        ("regular l",l,u*(u+e)*b/6),
        ("regular t^2",t**2,u*(u**2-1)*(u+2*e)/24),
        ("Sz: identity",t*S,n),
        ("Sz: involution",t*q**2,n),
        ("Sz: order four",t*2*q,2*n)]:
        rows.append((name+(" (-)" if e<0 else " (+)"),c,M))
rows += [("regular h",h,(u**2-1)*b/3),
         ("regular q^2+1",q**2+1,u**2*(u**2-1)/4),
         ("regular b^2",b**2,(u**2-4)*(u**2-1)/12)]
delta=s.factor(sum(M/c for _,c,M in rows))
assert delta.subs(u,2)==s.Rational(200343287,323749075)
print("zero family | c at q=8 | class multiplicity at q=8")
for name,c,M in rows:
    print(name,c.subs(u,2),M.subs(u,2),sep=" | ")
print("number of zero classes at q=8:",sum(M.subs(u,2) for _,_,M in rows))
print("total mixed contribution at q=8:",
      s.factor(sum(M/c for name,c,M in rows if "involution" in name or "order four" in name)).subs(u,2))
print("generic number of zero classes:",s.factor(sum(M for _,_,M in rows)))

# A shorter sign certificate: these three regular families alone
# suffice, and their masses increase as their torus orders increase.
ell=[q**2+q+1+e*2*u*(q+1) for e in (-1,1)]
lower=s.factor(sum((1-1/t)/12 for t in ell)+(1-3/h)/6)
assert s.factor(lower-sum(M/c for name,c,M in rows if name.startswith(("regular l","regular h"))))==0
for t in [*ell,h]:
    p=s.Poly(t.subs(u,u+2),u)
    assert min(p.all_coeffs())>0
print("three-family lower bound for every m>=1:",lower.subs(u,2))
print("its excess over 89/325:",lower.subs(u,2)-s.Rational(89,325))
print("available table-system executables:",{n:which(n) for n in ("gap","julia","sage")})
```
