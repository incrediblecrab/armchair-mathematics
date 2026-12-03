```python
from math import comb
from fractions import Fraction
from random import Random
from itertools import product
import sympy as sp

x,y,z,w,t,h,k = sp.symbols("x y z w t h k")
D = x*z+y*w
A = (y+h*(x+t))*(w+k*(z+t))*(D+t*(z+y*k))*(D+t*(x+w*h))
terms = [(*v,int(lam)) for v,lam in sp.Poly(A,x,y,z,w,t,h,k).terms()]

def C(n,r):
    return comb(n,r) if 0 <= r <= n else 0

# N=J+H=W+K, p=I-m+N-2, q=Z-m+N-2.
# Output indices 0,...,4 correspond to numerator t-powers H+K-2,...,H+K+2.
def direct(m,N,H,K,p,q):
    out = [0]*5
    for a,b,c,d,e,f,g,lam in terms:
        L=b+f
        assert L==d+g
        s=N-L
        if 0 <= H-f <= s <= m and 0 <= K-g <= s:
            out[2+e-f-g] += (lam*C(m,s)*C(s,H-f)*C(s,K-g)
                               *C(H,p+2-L-a)*C(K,q+2-L-c))
    return out

# Proposed factorization:
# [v^(N-1)] (1+v)^m (X0(t)+v X1(t))(Z0(t)+v Z1(t)).
def pair(N,H,p):
    a,b,c,d = C(N,H),C(N-1,H-1),C(N-1,H),C(N-2,H-1)
    u,v,w = C(H,p),C(H,p-1),C(H,p-2)
    return ((b*w,(a+b)*v,a*u), (d*w,c*v) if N>=2 else (0,0))

def compact(m,N,H,K,p,q):
    X,Z = pair(N,H,p),pair(N,K,q)
    out = [0]*5
    for i,j in product(range(2),repeat=2):
        scale = C(m,N-1-i-j)
        for l,b in enumerate(X[i]):
            for r,d in enumerate(Z[j]):
                out[l+r] += scale*b*d
    return out

def check(key):
    v = compact(*key)
    assert direct(*key)==v, key
    assert all(v[i]**2*C(4,i-1)*C(4,i+1) >= v[i-1]*v[i+1]*C(4,i)**2
               for i in (1,2,3)), (key,v)
    nz=[i for i,a in enumerate(v) if a]
    assert not nz or len(nz)==nz[-1]-nz[0]+1
    return bool(nz)

total=nonzero=0
for m in range(7):
    for N in range(1,m+4):
        for H,K in product(range(N+1),repeat=2):
            for p,q in product(range(H+3),range(K+3)):
                total += 1
                nonzero += check((m,N,H,K,p,q))
print("Exhaustive compact vs direct, Newton bounds and interval support: grids/nonzero",
      total,nonzero,flush=True)

rng=Random(1701)
for _ in range(1500):
    m=rng.choice((15,31,64,127,256,511,1024))
    a,b,c,d,e,f,g,lam=rng.choice(terms)
    L=b+f
    s=rng.randrange(m+1)
    H=f+rng.randrange(s+1)
    K=g+rng.randrange(s+1)
    key=(m,s+L,H,K,L+a-2+rng.randrange(H+1),L+c-2+rng.randrange(K+1))
    assert check(key)
print("1500 nonzero larger-m grids also agree exactly",flush=True)

# Exact symbolic interlacing certificate for a pair.
a,b,c,d,U,V,W = sp.symbols("a b c d U V W")
X0=a*U*t**2+(a+b)*V*t+b*W
X1=c*V*t+d*W
negative_remainder = W*(a*d**2*(V**2-U*W)+(a*d-b*c)*(c-d)*V**2)
assert sp.expand(sp.resultant(X1,X0,t)+negative_remainder)==0
print("Verified symbolic resultant = -W*(a*d^2*(V^2-U*W)+(a*d-b*c)*(c-d)*V^2)")

for r in (1,2,8,32,128):
    # m=2r-1, N=H=K=2r, p=q=r+1
    v=compact(2*r-1,2*r,2*r,2*r,r+1,r+1)
    normalized=[Fraction(e,v[0]) for e in v]
    T=Fraction(2*(r+1),r)
    assert normalized==[1,2*T,T*T+2,2*T,1]
    print("r",r,"normalized five entries",*[str(e) for e in normalized])
```
