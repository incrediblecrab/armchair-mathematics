```python
import sympy as S
p, c = S.symbols("p c")
x = S.symbols("x:9")
u = [S.prod(x[3*i:3*i+3]) for i in range(3)]
v = [S.prod(1-z for z in x[3*i:3*i+3]) for i in range(3)]
Q = c + sum(((1-c)*u[i]-c*v[i])*(1-u[(i+1)%3]-v[(i+1)%3]) for i in range(3))
mons = S.Poly(Q, *x, c).monoms()
assert all(max(m) <= 1 for m in mons)
rows = {(sum(m[:-1]), m[-1]) for m in mons}
maxrows = sorted((r,s) for r,s in rows if not any(
    R >= r and T >= s and (R,T) != (r,s) for R,T in rows))
print("maximal support profiles:", maxrows)
assert maxrows == [(4,1),(5,0)]

q = S.factor(Q.subs(dict.fromkeys(x,p)))
F = 9*p**2*(1-p)*(3*p-1)-1
assert S.expand(q.subs(c,p**2)-p-p*(1-p)*F) == 0
a = S.factor(S.diff(q,p).subs(c,p**2))
b = S.factor(S.diff(q,c))
print("signed peripheral derivative sum:",a,"center derivative:",b)

def enclosure(e,l,h):
    cs = S.Poly(e,p).all_coeffs()
    lo = hi = cs[0]
    for k in cs[1:]:
        products = [z*w for z in (lo,hi) for w in (l,h)]
        lo,hi = min(products)+k,max(products)+k
    return lo,hi

roots = S.polys.polytools.intervals(F,eps=S.Rational(1,10**12))
assert S.Poly(F,p).count_roots(0,1) == 2
for (l,h),mult in roots:
    if not (0 < l <= h < 1): continue
    A = max(map(abs,enclosure(a,l,h)))
    B = max(map(abs,enclosure(b,l,h)))
    g = 5-2*h*B
    assert g>0 and g**2>5*A**2
    m = (l+h)/2
    am,bm = abs(a.subs(p,m)),abs(b.subs(p,m))
    rho = (am+S.sqrt(am**2+8*m*bm))/2
    print("isolating interval:",(l,h),"multiplicity:",mult,
          "p, |a|, |b|, rho^2:",*[float(z) for z in (m,am,bm,rho**2)])
```
