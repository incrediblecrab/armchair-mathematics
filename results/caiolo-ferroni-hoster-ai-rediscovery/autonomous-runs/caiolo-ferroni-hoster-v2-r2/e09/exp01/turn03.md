```python
import sympy as S
q,n,L,I,z = S.symbols("q n L I z")
a=(q**4-1)*(q**3-1)*(1-n-L+I)
b=(-2*q**7+3*q**4+3*q**3-3
   +n*(q**7-q**5-3*q**4-3*q**3+q**2+q+2)
   +L*(q**7-q**6-q**5-2*q**4-2*q**3+3)
   +I*(q**2+q+1)*(q**4+q**3+q-2))
c=1-q**4-q**3+n*q*(q-1)*(q+1)**2+L*(q**6+q**5-1)+I*q*(q+1)
# A stronger, potentially sharp certificate: if R>0 then
# q²(b²-8ac) = (q²c-2a)² + R(2qb-R) > 0.
R=S.Poly(q*b-2*a-q*q*c,n,L,I)
k,u,v,w=[R.coeff_monomial(i) for i in (1,n,L,I)]
print("R slopes:",[S.factor(f) for f in (k,u,v,w)])
# Every spanned line has >=2 points; at each point, spanned lines
# have distinct directions and disjoint nonempty sets of other points.
# Hence 2L <= I <= n min(q+1,n-1).
# Substitute these bounds with the correct signs; the sparse branch is
# concave in n and the dense branch is affine in n.
h=S.expand(v+2*w)
sparse=S.expand(2*k+2*u*n+h*n*(n-1))
dense=S.expand(2*k+2*u*n+h*n*(q+1))
def asc(f,base):
    return S.Poly(S.expand(f).subs(q,z+base),z).all_coeffs()[::-1]
for name,f in [("-v",-v),("-h",-h),("sparse at n=3",sparse.subs(n,3)),
               ("at n=q+2",dense.subs(n,q+2)),("dense slope",dense.diff(n))]:
    print(name,"q=3+z:",asc(f,3))
print("q=2 data (k,u,v,w,h)",[f.subs(q,2) for f in (k,u,v,w,h)])
for N,ell,ii in [(3,3,6),(4,6,12)]:
    print("q=2 R",N,R.as_expr().subs({n:N,L:ell,I:ii,q:2}))
m=S.symbols("m")
slab={n:m*q,L:q*q+m,I:m*q*(q+1)}
for f in (a,b,c):
    p=S.Poly(f.subs(slab).subs(m,q/2),q)
    print("half-slab leading degree, coefficient",p.degree(),p.LC())
A,B,C=[f.subs(slab).subs(m,q/2) for f in (a,b,c)]
print("half-slab ratio limit",S.limit(B**2/(4*A*C),q,S.oo))
# Is the discriminant strictly convex as a function of (L,I)?
def prod(j,k):
    return b.diff(j)*b.diff(k)-2*(a.diff(j)*c.diff(k)+a.diff(k)*c.diff(j))
hh=prod(L,L)*prod(I,I)-prod(L,I)**2
for name,f in [("half-Hessian leading principal minor",prod(L,L)),("determinant",hh)]:
    v0=asc(f,2)
    print(name,"degree,min coefficient,constant at q=2+z",len(v0)-1,min(v0),v0[0])
```
