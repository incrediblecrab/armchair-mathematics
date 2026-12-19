```python
from itertools import combinations as C
from functools import lru_cache, reduce
from math import gcd, prod
from collections import Counter
import numpy as np
from sympy import primerange, factorint

P = tuple(map(int, primerange(59,998)))
@lru_cache(None)
def chars(p):
    sq={t*t%p for t in range(1,p)}
    return tuple(0 if t==0 else 1 if t in sq else -1 for t in range(p))
@lru_cache(None)
def forced(M):
    return tuple(p for p in P if not any(
        all(chars(p)[(t+i)%p] != -e for i in M) for t in range(p) for e in (1,-1)))

def model(S):
    choices=[]
    for s in S:
        ds=[i-s for i in S if i!=s]
        L=prod(ds)
        r=[-L//d for d in ds]
        c=prod(int(p)**(k//2) for p,k in factorint(abs(reduce(gcd,r))).items())
        r=tuple(v//(c*c) for v in r)
        choices.append((max(map(abs,r)),s,r,L,c,L*L//c**5))
    _,s,r,L,c,y=min(choices)
    assert prod(-v for v in r)==y*y
    return s,r,L,c,y

# #J = (#C(F_p)^2 + #C(F_p^2))/2 - p.  The quadratic character
# over F_p^2 is the F_p-character of the norm, including at zero.
def order(r,p):
    chi=np.array(chars(p),dtype=np.int64)
    x=np.arange(p,dtype=np.int64)
    ns=next(i for i in range(2,p) if chi[i]<0)
    d=(ns*(x*x%p)%p)[:,None]
    norm=np.ones((p,p),dtype=np.int64)
    f=np.ones(p,dtype=np.int64)
    for z in r:
        v=(x-z)%p
        f=f*v%p
        norm=norm*((v*v-d)%p)%p
    n1=p+1+int(chi[f].sum())
    n2=p*p+1+int(chi[norm].sum())
    assert (n1*n1+n2)%2==0
    return (n1*n1+n2)//2-p

class Chart(Exception): pass

# Polynomial coefficients low to high. Only invert p-adic units.
class Poly:
    def __init__(self,m): self.m=m
    def trim(self,a):
        while a and not a[-1]: a.pop()
        return a
    def add(self,a,b,sign=1):
        m=self.m
        return self.trim([((a[i] if i<len(a) else 0)+sign*(b[i] if i<len(b) else 0))%m
                          for i in range(max(len(a),len(b)))])
    def mul(self,a,b):
        if not a or not b: return []
        t=[0]*(len(a)+len(b)-1)
        for i,v in enumerate(a):
            for j,w in enumerate(b): t[i+j]+=v*w
        return self.trim([v%self.m for v in t])
    def scale(self,a,k): return self.trim([v*k%self.m for v in a])
    def dv(self,a,b):
        assert b and b[-1]==1
        a=a[:]; q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            d=len(a)-len(b); z=a[-1]; q[d]=z
            for i,v in enumerate(b): a[d+i]=(a[d+i]-z*v)%self.m
            self.trim(a)
        return self.trim(q),a
    def rem(self,a,b): return self.dv(a,b)[1]
    def ex(self,a,b):
        q,r=self.dv(a,b)
        assert not r
        return q
    def unit(self,z):
        if gcd(z,self.m)!=1: raise Chart()
        return pow(z,-1,self.m)
    def inv(self,a,b):
        a=self.rem(a,b)+[0,0]
        if len(b)==2: return [self.unit(a[0])]
        assert len(b)==3
        h=(a[0]-b[1]*a[1])%self.m
        return self.scale([h,-a[1]], self.unit(a[0]*h+b[0]*a[1]**2))
    def red(self,U,V):
        if len(U)<=3: return U,V
        if len(U)==5:
            if len(V)!=4: raise Chart()
            self.unit(V[-1])
        W=self.ex(self.add(self.f,self.mul(V,V),-1),U)
        W=self.scale(W,self.unit(W[-1]))
        assert len(W)==3
        return W,self.rem(self.scale(V,-1),W)
    def dbl(self,A):
        u,v=A
        h=self.ex(self.add(self.f,self.mul(v,v),-1),u)
        h=self.rem(self.mul(h,self.inv(self.scale(v,2),u)),u)
        return self.red(self.mul(u,u),self.add(v,self.mul(u,h)))
    def plusP(self,A):
        u,v=A
        a=u[0]; b=v[0] if v else 0
        h=((self.y-b)*self.unit(a))%self.m
        return self.red([0]+u,self.add(v,self.scale(u,h)))
    def setup(self,r,y):
        self.y=y%self.m
        self.f=[1]
        for z in r: self.f=self.mul(self.f,[-z%self.m,1])
        self.D=([0,1],[self.y])
        self.two=self.dbl(self.D)
        v=self.two[1]
        h=self.ex(self.add(self.f,self.mul(v,v),-1),[0,0,1])
        b=(h[0] if h else 0)*self.unit(2*self.y)%self.m
        self.three=self.red([0,0,0,1],self.add(v,[0,0,b]))
    def multiple(self,n):
        if n==1: return self.D
        t=bin(n)[2:]
        a=self.two if t[1]=='0' else self.three
        for bit in t[2:]:
            a=self.dbl(a)
            if bit=='1': a=self.plusP(a)
        return a

@lru_cache(None)
def cert(S,p):
    s,r,L,c,y=model(S)
    n=order(r,p)
    A=Poly(p*p); A.setup(r,y)
    F=Poly(p)
    for k in range(3,120):
        try:
            u,v=A.multiple(k)
            U,V=A.multiple(n+k)
            u0=F.trim([z%p for z in u])
            v0=F.trim([z%p for z in v])
            assert u0==F.trim([z%p for z in U]) and v0==F.trim([z%p for z in V])
            if len(u0)!=3 or (u0[1]**2-4*u0[0])%p==0: continue
            du=F.trim([((a-b)//p)%p for a,b in zip(U,u)])
            # For distinct roots h of u, sum g(h)/u'(h) = [X](g mod u).
            # Root motion is -p*du(h)/u'(h). Use dX/(2Y), X dX/(2Y).
            h=F.rem(F.mul(du,F.inv(F.scale(v0,2),u0)),u0)
            xh=F.rem([0]+h,u0)
            l0=-(h+[0,0])[1]%p
            l1=-(xh+[0,0])[1]%p
            if l1: return (p,n,k,u,v,U,V,l0,l1)
            return None
        except Chart: continue
    return None

boundary_rank1=[
(0,1,4,51,53,55),(0,1,2,4,52,55),(0,1,2,51,54,55),(0,2,51,52,53,55),
(0,1,2,4,51,53),(0,1,3,51,53,55),(0,2,3,4,51,53),(0,2,3,4,53,55),
(0,2,3,51,52,53),(0,2,4,51,54,55),(1,2,51,53,54,55),(2,4,51,52,53,55),
(0,1,2,4,53,54),(0,1,4,53,54,55),(0,2,4,52,54,55),(2,3,4,52,53,55),
(2,4,51,53,54,55)]
# Encode the 32 boundary-cover cases printed in turn 1.
rows={"12":"12 124 13 14 23 234 24 34","124":"124 13 14 23 234 24 34",
      "13":"13 14 23 234 24 34","14":"14 23 234 24 34",
      "23":"23 234 24","234":"234 24","24":"24"}
cases=[(a,b,tuple(sorted({0,55}|set(map(int,a))|{55-int(v) for v in b})))
       for a,bs in rows.items() for b in bs.split()]
assert len(cases)==32
def find(M,sextets):
    for p in forced(M):
        for S in sextets:
            if set(S)<=set(M):
                z=cert(S,p)
                if z: return S,z
    return None
ok=0
for a,b,M in cases:
    choices=[S for S in boundary_rank1 if set(S)<=set(M)]
    if not choices: continue
    f=find(M,choices)
    print("boundary",a,b,f,flush=True)
    ok+=bool(f)
print("certified whole boundary cases:",ok,"of 32",flush=True)
base={0,1,4,19,29,33,38,46,52,53,55}
named=[tuple(sorted(base|{i,j})) for i in (8,12) for j in (30,39)]
U=(0,3,5,10,14,17,28,33,39,48,54,55,56)
extra=[(30,33,38,46,52,53),(33,38,39,46,53,55),(33,39,48,54,55,56),
       (0,3,5,10,14,17),(0,3,10,14,17,28)]
for M in named+[U]:
    print("explicit",M,"certificate",find(M,extra),flush=True)
```
