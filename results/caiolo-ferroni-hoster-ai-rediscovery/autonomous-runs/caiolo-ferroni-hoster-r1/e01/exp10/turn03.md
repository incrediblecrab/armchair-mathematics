```python
import sympy as s
from math import comb

# Keep the generating-function variable independent of the kernel variable.
# E sends binom(k-1,j) to ((w-1)/2)^j.
y, w, k, P, L, v, t = s.symbols("y w k P L v t")
F = P*v
x = (y-1)/(y+1)

def Z(t):
    return s.Matrix([[1,P*t,L*t**2,t**3], [0,1,v*t,t**2],
                     [0,0,1,t], [0,0,0,1]])

N = (Z(-1).inv()*Z(-t)-s.eye(4)).applyfunc(s.expand)
f = s.factor(sum(s.prod(k-i for i in range(j))*(N**j)[0,3]/s.factorial(j)
                 for j in (1,2,3)).subs(t,x)/(1-x)**3)

def E(f, degree):
    vals = [s.expand(f.subs(k,j+1)) for j in range(degree+1)]
    coeffs = []
    while vals:
        coeffs.append(vals[0])
        vals = [s.expand(b-a) for a,b in zip(vals,vals[1:])]
    return s.expand(sum(c*((w-1)/2)**j for j,c in enumerate(coeffs)))

A, B, C, D = F, F-P-L, F-L-2*P+3, L-1
K = A*w**2+2*B*y*w+C*y**2-D
assert s.expand(8*E(f,3)-(1+w)*K) == 0
assert s.expand(K.subs(w,1)-(4+2*(P-3)*(1+y)+C*(1+y)**2)) == 0
assert s.expand(K.subs(w,-1)-(4+2*(P-3)*(1-y)+C*(1-y)**2)) == 0
disc4 = s.discriminant(K,w)/4
assert s.expand(disc4-((1-y**2)*A*D+y**2*((P-L)**2+4*(P*L-F)))) == 0
print("Verified 8 E(f)/(1+w) = A*w^2+2*B*y*w+C*y^2-D.")
print("Verified endpoint square expansions and convex-combination discriminant.")

u = s.symbols("u")
blocks = [{P:u+4,L:(u+4)*(u+3)/2,v:u+3},
          {P:(u+2)**2+(u+2)+1,L:(u+2)**2+(u+2)+1,v:u+3}]
for label,sub in zip(("U, n=u+4","PG, q=u+2"),blocks):
    vals = [s.Poly(p.subs(sub),u) for p in (A,B,A-B,C,D,P-3,P*L-F)]
    assert all(p.eval(0)>0 and all(c>=0 for c in p.all_coeffs()) for p in vals)
    print(label, "A,B,A-B,C,D,P-3,PL-F:",
          [s.factor(p.as_expr()) for p in vals])

# Verify the product normalization and the endpoint identities needed to
# remove the universal factor (1+w) before restricting to the diagonal.
a,b,n,q = 1,2,4,2
fu = f.subs({P:n,L:comb(n,2),v:n-1})
fp = f.subs({P:q*q+q+1,L:q*q+q+1,v:q+1})
prod = s.expand(fu**a*fp**b)
R = 3*(a+b)
Q = E(prod,R)
assert Q.subs(w,-1) == 0
assert s.expand(-2*Q.diff(w).subs(w,-1)-prod.subs(k,-1)) == 0
assert s.expand(Q.subs(w,1)-prod.subs(k,1)) == 0
S = s.cancel(Q/(1+w))
assert s.Poly(S,w).degree()==R-1 and s.Poly(S,w,y).total_degree()==R-1
H = s.Poly(s.cancel(2*(1-t)**(R-1)*S.subs(w,y).subs(y,(1+t)/(1-t))),t)
assert H.all_coeffs()[::-1] == [192,37472,743963,3741487,6263486,3741487,743963,37472,192]
print("Mixed product: endpoint identities verified; recovered H* =",H.as_expr())
```
