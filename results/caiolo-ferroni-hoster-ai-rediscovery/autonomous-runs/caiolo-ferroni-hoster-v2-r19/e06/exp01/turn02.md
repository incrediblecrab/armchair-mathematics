```python
import sympy as s
from functools import cache

q,z,n,L,I,p = s.symbols("q z n L I p")
@cache
def gauss(n,k):
    if k==0 or k==n:
        return 1
    return s.expand(gauss(n-1,k-1)+q**k*gauss(n-1,k))

u=[1,1]
for j in range(2,6):
    u.append(s.expand(u[-1]-z*u[-2]))
Q=[(-1)**j*v for j,v in enumerate(u)]
# Projected points stored per point, projected lines and planes in aggregate.
mult={(0,1):1,(0,2):L,(0,3):1,(1,2):I,(1,3):n,(2,3):1}
def transfer(old):
    states={(0,h):v for h,v in enumerate(old)}
    for e in (1,2,3):
        for h in range(3):
            a=0
            for (d,j),v in states.items():
                if j<=h and d<=e:
                    a-=v*gauss(2-j,h-j)*q**((e-d)*(2-h))*mult.get((d,e),1)*Q[e-d+h-j]
            states[e,h]=s.expand(a)
    out=sum(v*(n if e==1 else 1)*(-1)**(5-e-h+1)*u[5-e-h-1]
            for (e,h),v in states.items() if e+h<5)
    return s.Poly(out,z)
base=[transfer([int(i==j) for j in range(3)]) for i in range(3)]
gam0=base[0]
gam1=base[0]+base[1]
gamp=base[0]+p*base[1]+(p-1+z)*base[2]

def flagform(f):
    a,b,c=s.symbols("a b c")
    # a=n-1, b=L-1, c=I-n-L+1.
    v=s.Poly(f.subs({n:1+a,L:1+b,I:1+a+b+c}, simultaneous=True),a,b,c)
    return [s.factor(v.coeff_monomial(t)) for t in (1,a,b,c)]

for name,g in [("empty",gam0),("one",gam1),("p>=2",gamp)]:
    A,B,C=[g.nth(i) for i in range(3)]
    print(name)
    for label,f in [("A",A),("B",B),("C",C),("qB-2A-q^2C",q*B-2*A-q*q*C),
                    ("qB-A-q^2C",q*B-A-q*q*C)]:
        print(label,"in (1,n-1,L-1,I-n-L+1):",flagform(f))
    print("line+point J limit",
          s.limit((4*A*C/B**2).subs({n:q+2,L:q+2,I:3*(q+1),p:2}),q,s.oo))
assert [gam0.nth(i).subs({q:2,n:6,L:7,I:18}) for i in range(3)]==[630,2938,858]
```
