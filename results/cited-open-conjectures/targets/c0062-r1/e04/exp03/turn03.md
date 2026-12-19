```python
from collections import defaultdict
from functools import cache
from itertools import permutations
import sympy as sp

def product(f,g):
    out=defaultdict(int)
    for (a,b,d),x in f.items():
        for (c,e,j),y in g.items():
            out[a+c,b+e,d+j]+=x*y
    return {k:x for k,x in out.items() if x}

def ct(f):
    return {k:c for k,c in f.items() if k[:2]==(0,0)}

roots=list(permutations((1,0,-1)))
H={(0,0,0):1}
L={(a,b,0):1 for a,b,_ in roots}
for a,b,_ in roots:
    for d in (0,1):
        H=product(H,{(0,0,0):1,(a,b,d):-1})
HL=product(H,L)
K=defaultdict(int,product(ct(H),HL))
for k,v in product(ct(HL),H).items():
    K[k]-=v
K={k:v for k,v in K.items() if v}
D=[ct(product(K,L)).get((0,0,i),0) for i in range(13)]
orbits=defaultdict(lambda:[0]*13)
for (a,b,d),v in K.items():
    orbits[tuple(sorted((-a,-b,a+b),reverse=True))][d]+=v

# The first finite-s correction to the reversed, factorial-normalized
# polynomial comes from the terms linear in y=z^s in the four Gaussian
# numerator tails. Sum over p with the Durfee-rectangle identity and
# its z^(-p) moment, (1+z^w)/(z;z)_infty.
z=sp.symbols("z")
theta=psi=0
for wt,c in orbits.items():
    Q=sum(i*i for i in wt)//2
    orb=z**Q*sum(v*z**d for d,v in enumerate(c))
    theta+=orb
    psi+=orb*sum(z**i+z**(-i) for i in wt)
C=sp.factor((1+z**3+z**6-z*psi/theta)/(1-z))
print("first correction C(z) in rev(A)/[3s]! = 1+z^s C(z)+...:",C,flush=True)

def ratio(s,cap):
    # Compute independently of the tail approximation, with finite Gaussians.
    n=cap+2
    def conv(a,b):
        c=[0]*n
        for i,v in enumerate(a):
            if v:
                for j in range(min(n-i,len(b))):
                    c[i+j]+=v*b[j]
        return c
    def factor(a,d,inverse=False):
        for i in (range(d,len(a)) if inverse else range(len(a)-1,d-1,-1)):
            a[i]+=a[i-d] if inverse else -a[i-d]
    @cache
    def G(m,r):
        assert 0<=r<=m
        r=min(r,m-r)
        a=[1]+[0]*(n-1)
        for i in range(1,r+1):
            factor(a,m-r+i)
            factor(a,i,True)
        return a

    rev=[0]*n
    for (w,u,v),ker in orbits.items():
        Q=(w*w+u*u+v*v)//2
        for p in range(s-max(w,-v)+1):
            d=Q+p*(p+w)
            if d>=n:
                break
            a=conv(G(s,p+w),G(s,p))
            a=conv(a,G(2*s-w-2*p,s+u-p))
            a=conv(a,ker)
            for i in range(n-d):
                rev[i+d]+=a[i]
    assert rev[:2]==[0,36]
    a=rev[1:]
    for i in range(len(a)):
        v=a[i]-sum(D[j]*a[i-j] for j in range(1,min(12,i)+1))
        a[i],rem=divmod(v,D[0])
        assert rem==0
    # F/[3s]! after cancelling all (1-z)^(-3s) factors.
    for i,row in enumerate((3,)*(s-1)+(2,1),1):
        for j in range(1,row+1):
            factor(a,2*(row-j)+(s+2-j)-i+1)
    for i in range(1,3*s+1):
        factor(a,i,True)
    G.cache_clear()
    return a

top=160
N,E=map(lambda a:sp.Poly(a,z),sp.fraction(C))
cv=[]
for i in range(top+1):
    v=N.nth(i)-sum(E.nth(j)*cv[i-j] for j in range(1,min(i,E.degree())+1))
    v=sp.cancel(v/E.nth(0))
    assert v.is_Integer
    cv.append(int(v))
print("linear correction coefficients, offsets 0..15:",cv[:16],flush=True)

for s in (3,4,5,8,12,16,24,32,48):
    a=ratio(s,3*s+6)
    diff=[a[i]-(i==0)-(cv[i-s] if i>=s else 0) for i in range(len(a))]
    j=next((i for i,x in enumerate(diff) if x),None)
    print("s, first departure from linear correction, first six residuals:",
          s,j,None if j is None else diff[j:j+6],flush=True)
```
