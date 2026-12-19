```python
from math import comb, prod
from fractions import Fraction as R

def poch(x, k):
    return prod(range(x, x+k))

def G(t,r,s):
    return R(prod(poch(t+i,s) for i in range(r)),
             prod(poch(1+i,s) for i in range(r)))

def binom(a,b):
    return comb(a,b) if 0 <= b <= a else 0

def free(paths,M,e):
    return (prod(binom(M+p+e,2*p+e+1) for p in paths) *
            prod(R(q-p,p+q+e+1) for j,q in enumerate(paths) for p in paths[:j]))

def Fpaths(t,r,s):
    # One fixed start (3,1), all other starts free at x=1.
    N,e=t+r-2,s-r
    ps=list(range(r))
    return sum((-1)**(r-1-p)*binom(N+p+e-2,2*p+e-2)*
               free(ps[:p]+ps[p+1:],N,e) for p in ps)

def Qpaths(t,r,s):
    # First two starts fixed at the largest two z-values.
    N,e=t+r-2,s-r
    ps=list(range(r))
    b=lambda p,z:binom(z+p+e,2*p+e)
    ans=0
    for q in range(r):
        for p in range(q):
            det=b(p,N-1)*b(q,N)-b(p,N)*b(q,N-1)
            rem=[k for k in ps if k not in (p,q)]
            ans+=(-1)**(2*r-3-p-q)*det*free(rem,N-1,e)
    return ans

def Fformula(t,r,s):
    return (G(t,r,s)-4*G(t-1,r,s)+
            (3+r*s*(R(1,t+r-3)+R(1,t+s-3)))*G(t-2,r,s))

for n in range(12,33):
    r,s=n//2,(n+1)//2
    for t in (1,2,3,7,13):
        f=Fformula(t,r,s)
        assert f==Fpaths(t,r,s)
        q=Qpaths(t,r,s)
        assert (G(t+1,r,s)-3*G(t,r,s)+3*G(t-1,r,s)-G(t-2,r,s)-q
                == Fformula(t+1,r,s))
        if n==12:
            print("seed t, F, Q:",t,f,q)
print("Both boundary-minor formulas agree with the simplified product expression.")

def multiply(p,k):
    return [k*p[0]]+[p[i-1]+k*p[i] for i in range(1,len(p))]+[p[-1]]
def poly(offsets):
    p=[1]
    for k in offsets:
        p=multiply(p,k)
    return p

def residual(r,s):
    # K F(t) = H(t) P(t), H = product_{i<r-1,j<s-1}(t+i+j), i,j >= 0.
    # A0, A1, A2 represent K G(t-m) / H for m=0,1,2.
    a0=poly([*range(s-1,s+r-2),*range(r-1,r-1+s)])
    a1=poly([*range(-1,s-1),*range(s-1,s+r-2)])
    b=poly([*range(-2,s-3),*range(-1,r-3)])
    br,bs=multiply(b,r-3),multiply(b,s-3)
    a2=multiply(br,s-3)
    p=[x-4*y+3*z+r*s*w for x,y,z,w in zip(a0,a1,a2,
        [u+v for u,v in zip(br,bs)]+[0])]
    assert p[-3:]==[0,0,0] and p[-4]>0
    return p[:-3]

ns=[*range(12,257),384,512,1024]
total=0
for n in ns:
    r,s=n//2,(n+1)//2
    p=residual(r,s)
    if n<=32:
        t=4
        value=sum(v*t**k for k,v in enumerate(p))
        H=prod(poch(t+i,s-1) for i in range(r-1))
        assert Fpaths(t,r,s)==R(value*H,prod(poch(i+1,s) for i in range(r)))
    assert all(v>0 for v in p),(n,next(i for i,v in enumerate(p) if v<=0))
    total+=r*s-3
    if n in (12,13,64,256,512,1024):
        print("n",n,"degree F",r*s-3,"positive residual coefficients",len(p),
              "linear coefficient",R(1,(r+s-1)*comb(r+s-2,r-1)),flush=True)
print("n tested:",len(ns),"positive coefficients of F certified:",total)
```
