```python
# Pair-symmetric f=(a,a,b,b): take independent coordinates d1,d2,d3 in
# which the supported pencil is exactly diag(2a,2b,2(a+b)). Test fourth
# contact at BOTH pair contractions, including the sign of the discrepancy.
import itertools as it
import sympy as s

a,b,S,u,v=s.symbols('a b S u v', positive=True)
z=s.Matrix([(S+u)/2,(S-u)/2,(-S+v)/2,(-S-v)/2])
wp=list(it.combinations(range(4),2))
def W(x):
    return s.Matrix([[x[0]+x[1],0,0,0],[0,x[0]+x[1],0,0],
                     [0,0,x[0]-x[1],x[2]-x[3]]])
V=[]; C=[]
for j in range(4):
    w=W(s.eye(4)[:,j]-s.ones(4,1)/4)
    Vj=w.reshape(12,1)
    D=s.Matrix(6,12,lambda k,h:
        w[h//4,wp[k][0]]*int(h%4==wp[k][1])-w[h//4,wp[k][1]]*int(h%4==wp[k][0]))
    V.append(Vj)
    C.append(Vj*Vj.T+D.T*D)
J=s.kronecker_product(s.diag(1/(2*a),1/(2*b),1/(2*(a+b))),s.eye(4))
q=J*W(z).reshape(12,1)
r=(q.T*W(z).reshape(12,1))[0]
Cz=sum((x*M for x,M in zip(z,C)),s.zeros(12))
Cmean=sum(C,s.zeros(12))/4
h=-(q.T*Cz*q)[0]
kL=((Cz*q).T*J*(Cz*q))[0]-r*(q.T*Cmean*q)[0]

pairs=[(0,1),(2,3),(4,5),(6,7)]
bad={frozenset(pairs[i]+pairs[j]) for i,j in wp if (i,j)!=(2,3)}
t,Y=s.symbols('t Y')
x=[a,a,b,b]+[t*l+Y/4 for l in z]
p=s.Poly(sum(s.prod(x[i] for i in I) for I in it.combinations(range(8),4)
             if frozenset(I) not in bad),t,Y)
c=lambda i,j:p.coeff_monomial((i,j))
assert s.cancel(r*c(0,1)+c(2,0))==0
assert s.cancel(h*c(0,1)+c(3,0)+c(1,1)*r)==0
kP=-(c(4,0)+c(2,1)*r+c(0,2)*r**2+c(1,1)*h)/c(0,1)
gap=s.Poly(s.cancel(kP-kL),S,u,v)
print('polynomial minus canonical Schur fourth coefficient:')
for ex,coef in gap.terms():
    print(ex,s.factor(coef))
print('pair-contraction pole at a=0 on the curvature-null directions S=0:',
      s.factor(s.limit(a*gap.as_expr().subs(S,0),a,0,dir='+')))
print('pair-contraction pole at b=0 on the same directions:',
      s.factor(s.limit(b*gap.as_expr().subs(S,0),b,0,dir='+')))
```
