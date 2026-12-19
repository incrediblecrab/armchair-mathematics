```python
from collections import Counter
import sympy as S

q, x = S.symbols("q x", positive=True)
P, N, K = q*q+q+1, q*q-q+1, q**4-q*q+1
M = q**12*(q**8+q**4+1)*(q**6-1)*(q*q-1)
def sl2(t):
    return t*(t*t-1)
H = sl2(q)*sl2(q**3)

# Independently determine the triality-stable geometric unipotent classes
# in adjoint D4 (its rational points are the same finite triality group).
def partitions(n, top):
    if not n:
        yield ()
    for i in range(min(n, top), 0, -1):
        for rest in partitions(n-i, i):
            yield (i,)+rest

stable = {}
for part in partitions(8, 8):
    a = Counter(part)
    if any(d%2 == 0 and m%2 for d,m in a.items()):
        continue
    weights = sorted((i for d in part for i in range(d-1,-d,-2)), reverse=True)
    for sign in ([1,-1] if all(d%2 == 0 for d in part) else [1]):
        h1,h2,h3,h4 = weights[:4]
        h4 *= sign
        diag = (h1-h2,h2-h3,h3-h4,h3+h4)
        if not (diag[0] == diag[2] == diag[3]):
            continue
        dim = (sum(sum(d>=i for d in part)**2 for i in range(1,9)) -
               sum(d%2 for d in part))//2
        # Connected reductive rank of the unipotent centralizer: factors
        # SO(m_d) for odd d, Sp(m_d) for even d.
        redrank = sum(m//2 for m in a.values())
        # S(product O(m_d)) component signs, modulo the scalar -I in PSO.
        comp = 2**(sum(d%2 for d in a)-1)
        if any(d%2 and m%2 for d,m in a.items()):
            comp //= 2
        stable[part] = (diag,dim,redrank,comp)
print("Triality-fixed partition: weighted diagram, centralizer dimension, reductive rank, adjoint component order")
for part, val in sorted(stable.items()):
    print(part, val)
pure_odd = sorted(val[1] for val in stable.values() if val[2:] == (0,1))
assert pure_odd == [4,6]

# Each Jordan series entry gives: multiplicity of the semisimple class,
# number of positive roots, semisimple centralizer, and the unipotent rows
# (number of rational classes per semisimple class, mixed centralizer).
rows = []
def add(m,r,c,unip):
    assert S.cancel(sum(k*S.sympify(c)/ci for k,ci in unip)-q**(2*r)) == 0
    rows.extend((S.factor(m*k),S.factor(ci)) for k,ci in unip)
for m,z in (
    (q*(q-1)*(q+1)*(q+2)/24,P**2),
    (q*(q-2)*(q-1)*(q+1)/24,N**2),
    (q**2*(q**2-1)/4,K),
    ((q-1)*(q**3-q**2+q-3)/12,(q+1)**2*N),
    ((q-3)*(q**3-q**2-q-5)/12,(q-1)**2*P),
    ((q-1)*(q**3+q**2+q-1)/4,(q**2-1)*P),
    ((q-1)*(q**3-q**2-q-1)/4,(q**2-1)*N)):
    add(m,0,z,[(1,z)])
for m,z,t,r in (
    ((q**3-q**2-q-3)/2,(q-1)*P,q,1),
    ((q-1)*(q**2+1)/2,(q+1)*N,q,1),
    ((q-3)/2,q-1,q**3,3),
    ((q-1)/2,q+1,q**3,3)):
    c = z*sl2(t)
    add(m,r,c,[(1,c),(1,z*t)])
for e,z in ((1,P),(-1,N)):
    c = z*q**3*(q*q-1)*(q**3-e)
    add(q*(q+e)/2,3,c,[(1,c),(1,z*q**3*(q-e)),(1,z*q**2)])
add(1,4,H,[(1,H),(1,q*sl2(q**3)),(1,q**3*sl2(q)),(2,2*q**4)])
add(1,12,M,[(1,c) for c in
    [M,q**12*(q**6-1),q**10*(q*q-1),2*q**8*P,2*q**8*N]
    + [q**d for d in pure_odd]])

mass = S.cancel(sum(m/c for m,c in rows))
kG = S.expand(sum(m for m,c in rows))
assert mass == 1 and S.expand(kG-(q**4+q**3+q**2+q+6)) == 0
print("Full generic table: row families, number of classes, normalized size sum:",len(rows),kG,mass)
odd = []
for m,c in rows:
    assert S.Poly(c,q).domain == S.ZZ
    if c.subs(q,1)%2:
        odd.append((m,c))
print("All odd-centralizer rows:",odd)
print("At q=3 (class multiplicity, centralizer):",[(m.subs(q,3),c.subs(q,3)) for m,c in odd])

delta = S.factor(sum(m/c for m,c in odd))
def even_poly(v):
    poly = S.Poly(v,q)
    assert all(i%2==0 for (i,),a in poly.terms())
    return sum(a*x**(i//2) for (i,),a in poly.terms())
a,b = S.fraction(delta)
f = S.factor(even_poly(a)/even_poly(b))
a,b = S.fraction(S.factor(f-S.Rational(1,3)))
print("x=q^2; delta-1/3 numerator, denominator:",a,b)
assert all(c>0 for c in S.Poly(a,x).all_coeffs())
print("1/3 minus target:",S.Rational(1,3)-S.Rational(89,325))
a,b = S.fraction(S.factor(-S.diff(f,x)))
print("negative derivative numerator coefficients in x:",S.Poly(a,x).all_coeffs())
print("negative derivative denominator:",b)
print("limit:",S.limit(f,x,S.oo))
for k in (3,5,7,9):
    order = M.subs(q,k)
    D = S.cancel(order*delta.subs(q,k))
    degree = S.cancel(order/H.subs(q,k))
    assert D.is_Integer and degree.is_Integer
    print("q, degree, |G|, D, delta, 325D-89|G|:",k,degree,order,D,delta.subs(q,k),325*D-89*order)
```
