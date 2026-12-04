```python
import sympy as s
r, m = s.symbols("r m")
seed = s.Poly(r**13*(r-1)**6*(2-r)**6, r)
f = s.Poly.from_dict({(n,): c*(n+1)*(n-8)*(n-12) for (n,),c in seed.terms()}, r)
h = (2*f+s.Poly(r,r)*f.diff())*s.Rational(1,6)
assert all(p.eval(a)==0 for p in (f,f.diff(),f.diff().diff(),h,h.diff()) for a in (1,2))
N = max(sum(abs(c)*2**n*n**j for (n,),c in p.terms())
        for p in (f,h) for j in (0,1,2))
B = 20*N  # Bounds |u|, |Du|, |G|, |DG| with D=r*d/dr and G=r*spatial_jacobian(u).
H = 0
for l in (2,4,6):
    k = -l-1
    p = s.Poly(s.legendre(l,m),m)
    v,v1,v2 = [sum(abs(c) for _,c in q.terms()) for q in (p,p.diff(),p.diff().diff())]
    H = max(H,(abs(k*(k-1))+2*abs(k))*v+(2*abs(k-1)+2)*v1+v2)

# Smooth by positive unit-mass averaging of u(x/lambda), 1<lambda<1+eta.
# The zero Mellin moments survive every dilation. In normalized dx/(4*pi),
# support volume <=9, sup velocity and gradient differences <=B*eta.
# The L2 contraction of Leray gives ||delta u_t||_2 <= 6 B^2 eta.
eta = s.Rational(1,2)**512
err = 54*H*B**3*eta
def ceil_log2(q):
    n = int(s.numer(q)).bit_length()-int(s.denom(q)).bit_length()
    return n + (1 if q > s.Integer(2)**n else 0)
print("B <= 2^%d, H <= %s; cubic response change <= 2^%d" %
      (ceil_log2(B),H,ceil_log2(err)))
rows = (s.Rational(38309805613740350696704908404977476,17194402941011477413461229),
       -s.Rational(424436736824881920361298451473837568,3529696096693553285932357925),
       -s.Rational(187463547481252007848147866980808192,262205995754378244097832303))
assert all(abs(a)>err for a in rows)
print("smooth self response enclosures:",[(s.floor(v-err),s.ceiling(v+err)) for v in rows])
assert all(R*2*(1+eta)<T for R,T in [(3,9),(9,27),(27,64)])

# A smooth core does not need numerical retuning of its splice. For any
# smooth cutoff chi=1 up to 1 and zero from 2 onward take f_core=r*chi,
# h_core=(2f_core+D f_core)/6, d_core=f_core. The two initial residual
# integrands simplify identically; the degree-2 one is a total derivative.
chi = s.Function("chi")(r)
fc = r*chi
hc = (2*fc+r*s.diff(fc,r))/6
I2 = s.Rational(24,35)*fc*(fc-2*hc)/r**3
I4 = s.Rational(12,7)*(fc-2*hc)**2/r**5
assert s.simplify(I2+s.Rational(4,35)*s.diff(chi**2,r))==0
assert s.simplify(I4-s.Rational(4,21)*s.diff(chi,r)**2/r)==0
print("smooth core residual C2 =",s.Rational(107,140)+s.Rational(4,35))
print("smooth core C4 = (4/21)*integral_1^2 chi'(r)^2/r dr > 0")
```
