```python
from math import comb,prod,log,exp
from functools import lru_cache
import sympy as sp
import numpy as np
C=lru_cache(None)
@C
def gb(n,k,q):
    if k==0 or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# Restrict a projective geometry over GF(q), q odd and >=7, to points
# selected by the quadratic character (0,+,-) of a quadratic form.
# Each subspace is classified by radical dimension and determinant class.
def study(q,selected):
    e=1 if q%4==1 else -1
    @C
    def order(n,d):
        if not n:return 1
        h=n//2
        if n%2:return 2*q**(h*h)*prod(q**(2*i)-1 for i in range(1,h+1))
        s=e**h*d
        return 2*q**(h*(h-1))*(q**h-s)*prod(q**(2*i)-1 for i in range(1,h))
    @C
    def iso(n,d,j):
        if not j:return 1
        if 2*j>n:return 0
        lines=(q**(n-1)-1)//(q-1)+(e**(n//2)*d*q**(n//2-1) if n%2==0 else 0)
        return lines*iso(n-2,d*e,j-1)//((q**j-1)//(q-1))
    @C
    def layer(rad,n,d,i):
        out=[]
        for a in range(min(rad,i)+1):
            v=i-a
            for u in range(min(v,n-v)+1):
                N=n-2*u;h=v-u;D=d*e**u
                z=gb(rad,a,q)*q**((rad-a)*v)*iso(n,d,u)
                if not z:continue
                for c in [1,-1]:
                    if not h and c!=1 or h==N and c!=D:continue
                    Z=a+u
                    if h==0:generated=0 in selected or not Z
                    elif h==1:generated=c in selected
                    elif h==2:generated=bool(selected-{0}) or c==e
                    else:generated=True
                    if generated:
                        count=z*order(N,D)//(order(h,c)*order(N-h,D*c))
                        out.append((Z,h,c,count))
        return out
    @C
    def poly(a,n,d,r):
        if not r:return (1,),(1,)
        acc=[0]*(r+2);end=[0]*(r+1)
        for i in range(r):
            t=r-i
            for A,N,D,z in layer(a,n,d,i):
                c=z*(-1)**(t-1)
                for j,v in enumerate(poly(A,N,D,i)[0]):
                    acc[j]+=c*v;acc[j+t+1]-=c*v;end[j+t]+=c*v
        for j in range(1,r+1):acc[j]+=acc[j-1]
        f=tuple(acc[:-1]);h=tuple(x-z for x,z in zip(f,end))
        assert not h[-1] and h[:-1]==h[-2::-1] and f==f[::-1]
        return f,h[:-1]
    return poly
def test(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    k=len(g)-1
    if k==2:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    scale=(log(g[0])-log(g[-1]))/k
    u=sorted(-z.real*exp(scale) for z in np.roots([
        exp(log(v)-log(g[0])+i*scale) for i,v in reversed(list(enumerate(g)))]))
    if min(u)>0 and all((-1)**j*sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))>0
                    for j,(a,b) in enumerate(zip(u,u[1:]),1)
                    for m,n in [((a*b)**.5).as_integer_ratio()]):
        return min((b-a)/(a+b) for a,b in zip(u,u[1:]))
    if sum(m for _,m in sp.Poly.from_list(g[::-1],sp.Symbol('x')).intervals())<k:return -1
    return 0
best=(2,None);count=0
for q in [7,9,13,31,257,65537]:
    for selected in [{0},{1},{-1,1},{0,1}]:
        p=study(q,selected)
        for n in range(3,14):
            for a in range(5):
                for d in [1,-1]:
                    for r in range(5,min(15,n+a)+1):
                        f,h=p(a,n,d,r);s=test(h);count+=1
                        if s<best[0]:best=s,(q,selected,n,a,d,r)
                        if s<0:print("FOUND",best,h);quit()
        p.cache_clear()
print("Certified real:",count,"closest:",best)
```

