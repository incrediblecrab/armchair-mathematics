```python
from collections import Counter
from itertools import accumulate
from math import factorial, prod
import sympy as sp

q,t=sp.symbols("q t")
U=t**2*(1+t)+q*t**3*(t-1)+q**2*(1-2*t**2+t**6)+q**3*(-t**6+t**5-t**4-t**3+t**2-t)
H=sp.Poly(U+q**7*t**6*U.subs({q:1/q,t:1/t},simultaneous=True),q,t).as_dict() if False else None
U=sp.Poly(U,q,t).as_dict()
H={**U,**{(7-a,6-i):x for (a,i),x in U.items()}}
H={p:int(x) for p,x in H.items()}

def pmul(A,B):
    C=Counter()
    for (a,i),x in A.items():
        for (b,j),y in B.items(): C[a+b,i+j]+=x*y
    return {p:x for p,x in C.items() if x}

def fact(f):
    return {p:int(v) for p,v in sp.Poly(f,q,t).as_dict().items()}

R=dict(H)
for fac in (q,1+q+q**2+q**3,1+q+q**2+q**3+q**4,1-t,1-t**2,1-t**2,1-t**3,
            q-t**2,q+t,1-q*t**2,1-q*t**3,q-t,q-t,1-q**2*t**3):
    R=pmul(R,fact(fac))
F=R
for j in (1,2,3): F=pmul(F,fact(q**j-t))
assert (len(R),max(map(abs,R.values())),len(F),max(map(abs,F.values())))==(502,722,710,3279)

# For the lower half d<=3k+2 only layers i<=3 of H can enter.
# The list followed by the affine tail is an exact description of every
# coefficient of [t^i]H/(1-q)^2, not just a finite sign sample.
def layer(i,e):
    return sum(x*max(0,e-a+1) for (a,j),x in H.items() if j==i)
for i in range(4):
    a0=sum(x for (a,j),x in H.items() if j==i)
    c0=sum((1-a)*x for (a,j),x in H.items() if j==i)
    print("layer, d=0..6, affine tail (slope, intercept) for d>=7:",
          i,[layer(i,e) for e in range(7)],(a0,c0))
assert all(sum((1,a,i)[h]*x for (a,i),x in H.items())==0 for h in range(3))
assert all(H[7-a,6-i]==x for (a,i),x in H.items())
assert min(layer(1,e) for e in range(10))>=-1 and min(layer(2,e) for e in range(10))>=-1
assert all(layer(3,e)==1 for e in range(3))

def poly(H,k,power):
    f=[0]*(1+max(a+k*i for a,i in H))
    for (a,i),v in H.items(): f[a+k*i]+=v
    for _ in range(power):
        f=list(accumulate(f))
        assert not f.pop()
    while f and not f[-1]: f.pop()
    return f

def bracket(f,h):
    z=[0]+list(accumulate(f))
    return [z[min(d+1,len(f))]-z[max(0,d+1-h)] for d in range(len(f)+h-1)]

for k in (4,5,6,7,24,25,37):
    f=[0]*11+poly(H,k,2)
    f=[x+y for x,y in zip(f+[0]*(k-1),[0]*(k-1)+f)]
    for h in (4,5,k-1,k-1,k-1,k-2,k-3,k,2*k,2*k,3*k,2*k-1,2*k+1,3*k+1,3*k+2):
        f=bracket(f,h)
    assert f==poly(F,k,15)
    assert f[:13]==[0]*13 and min(f[13:])==1 and len(f)==30*k+3
print("compact seed factorization and restored product verified")

# Independent checks of the family multiplier with the finite
# three-variable Macdonald constant term. P_(h,h,h)=(y1*y2*y3)^h.
# Evaluate at a base exceeding the coefficient bound to certify the
# entire polynomial by one integer equality, not just a point sample.
def direct_rectangle(m,k,base):
    h=2*m+1
    n=3*h
    w=base.bit_length()-1
    assert base==1<<w
    ell=3*m+2
    e=[1]
    for j in range(1,ell+2):
        if j>k:
            e.append(0)
        else:
            val,rem=divmod(e[-1]*((1<<(w*k))-(1<<(w*(j-1)))),(1<<(w*j))-1)
            assert rem==0
            e.append(val)
    def ep(j):
        return {(a,b):e[a]*e[b]*e[j-a-b] for a in range(k+1) for b in range(k+1)
                if 0<=j-a-b<=k}
    S=Counter(pmul(ep(ell),ep(ell-1)))
    S.subtract(pmul(ep(ell+1),ep(ell-2)))
    delta={(0,0):1}
    for dx,dy in ((1,-1),(-1,1),(1,0),(-1,0),(0,1),(0,-1)):
        for v in range(k):
            old=delta
            delta=Counter(old)
            for (a,b),c in old.items(): delta[a+dx,b+dy]-=c<<(w*v)
    ct=sum(c*delta.get((h-a,h-b),0) for (a,b),c in S.items())
    cp=prod(1-(1<<(w*(v+k*l))) for v in range(1,h+1) for l in range(3))
    ans,rem=divmod(cp*ct,delta[0,0])
    assert rem==0
    return ans

for m in (3,4,5):
    k=m+3; h=2*m+1; n=3*h
    shift=3*(k-1)*(k-5)
    C=[0]*shift+poly(F,k,15)
    for l in range(3):
        for v in range(6,h+1):
            C=bracket(C,v+k*l)
    full=list(C)
    for _ in range(n):
        full=[x-y for x,y in zip(full+[0],[0]+full)]
    bound=(6*h+1)*2**n*factorial(n)**2
    w=(bound+max(map(abs,full))).bit_length()
    predicted=sum(c<<(w*d) for d,c in enumerate(full))
    assert direct_rectangle(m,k,1<<w)==predicted
    ds=[d for d,c in enumerate(C) if c]
    d=(ds[0]+ds[-1])//2
    print("independent whole-polynomial identity: m,k,bits,support,endpoints,center,negative count:",
          m,k,w,(ds[0],ds[-1]),(C[ds[0]],C[ds[-1]]),(d,C[d]),sum(x<0 for x in C))
```
