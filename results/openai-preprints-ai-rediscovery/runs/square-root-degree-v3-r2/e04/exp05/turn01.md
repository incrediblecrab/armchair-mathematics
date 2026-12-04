```python
import sympy as S
p,c = S.symbols("p c")
u,v = p**3,(1-p)**3
t = 1-u-v
q = c+3*((1-c)*u-c*v)*t
a = S.factor(S.diff(q,p).subs(c,p**2))  # sum of nine identical signed derivatives
b = S.factor(S.diff(q,c))
F = 9*p**2*(1-p)*(3*p-1)-1
print("q-p =", S.factor(q.subs(c,p**2)-p))
print("peripheral sum, center derivative:",a,b)
# A supported peripheral triple followed by two peripherals gives (r,s)=(5,0).
# Other maximal rows use the center and four peripherals; (4+sqrt(24))/2 < 5.
# rho < sqrt(5) iff 5-2*p*abs(b) > sqrt(5)*abs(a).
def interval(e,l,h):
    cs = S.Poly(e,p).all_coeffs()
    lo = hi = cs[0]
    for k in cs[1:]:
        vals = [z*w for z in (lo,hi) for w in (l,h)]
        lo,hi = min(vals)+k,max(vals)+k
    return lo,hi
def abs_upper(ab):
    return max(abs(z) for z in ab)
for (l,h),mult in S.polys.polytools.intervals(F,eps=S.Rational(1,10**12)):
    if not (0 < l <= h < 1): continue
    A,B = abs_upper(interval(a,l,h)),abs_upper(interval(b,l,h))
    g = 5-2*h*B
    assert g>0 and g**2>5*A**2
    m = (l+h)/2
    am,bm = abs(a.subs(p,m)),abs(b.subs(p,m))
    rho = (am+S.sqrt(am**2+8*m*bm))/2
    print("isolating interval:",(l,h),"multiplicity:",mult,
          "p, |a|, |b|, rho^2:",*[float(z) for z in (m,am,bm,rho**2)])
`` `
