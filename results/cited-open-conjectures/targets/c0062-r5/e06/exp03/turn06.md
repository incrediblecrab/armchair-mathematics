```python
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import accumulate, product
from sympy import ZZ
from sympy.polys.rings import ring

R,z,u,Y = ring("z,u,Y", ZZ)
B = 8

@dataclass(frozen=True)
class Aff:
    a: int
    b: int

    def __add__(x,y):
        if isinstance(y,int): y=Aff(0,y)
        return Aff(x.a+y.a,x.b+y.b)

    def __sub__(x,y):
        if isinstance(y,int): y=Aff(0,y)
        return Aff(x.a-y.a,x.b-y.b)

    def at(x):
        return x.a*B+x.b

def ge(x,y):
    # Certify each branching decision on the entire ray s >= B.
    d=x-y
    v=d.at()>=0
    assert (d.a>=0 if v else d.a<=0), ("nonuniform comparison",x,y)
    return v

def dom(x,y):
    return all(ge(a,b) for a,b in zip(accumulate(x),accumulate(y)))

def key(f):
    return tuple(sorted((i,j,h,v) for (i,j,h),v in f.items() if v))

@cache
def merge(x,y):
    f=Counter({(i,j,h):v for i,j,h,v in x})
    f.update({(i,j,h):v for i,j,h,v in y})
    return key(f)

@cache
def M(e,w,W):
    if not dom(e,w): return {}
    if e==w: return {():1}
    excess=w[-1]-e[-1]
    assert excess.a==0 and excess.b in (0,1)
    out=Counter()
    for r in (range(len(e)-1) if excess.b else [-1]):
        f=list(e[:-1]); factors=Counter()
        if r>=0:
            f[r]-=1
            if not ge(f[r],e[r+1]) or not dom(f,w[:-1]): continue
            # Consecutive arms of the same leg telescope in b_f/b_e.
            for l in range(len(e)-r-1):
                a=e[r]-e[r+l]
                if not ge(a,1): a=Aff(0,1)
                b=e[r]-e[r+l+1]-1
                if not ge(b,a): continue
                for i,j,v in ((a-1,l+1,1),(b+1,l,1),
                              (b,l+1,-1),(a,l,-1)):
                    if not W or j==0:
                        assert i.a>=0
                        factors[i.b,i.a,j]+=v
        for p,c in M(tuple(f),w[:-1],W).items():
            out[merge(p,key(factors))]+=c
    return {p:c for p,c in out.items() if c}

def certify(S):
    y=z**S.b*Y**S.a
    al=(S+2,S+1,S,Aff(0,0))
    be=(S+1,S+1,S,Aff(0,1))
    states=[]
    for bits in product(range(2),repeat=3):
        b=(0,)+bits+(0,)
        e=tuple(al[i]+b[i]-b[i+1] for i in range(4))
        if all(ge(x,0) for x in e) and all(ge(i,j) for i,j in zip(e,e[1:])):
            states.append(e)
    states.sort(key=lambda e:tuple(x.at() for x in e),reverse=True)
    L={}
    for e in states:
        out=Counter(M(al,e,True))
        for f,lf in L.items():
            assert not dom(e,f)
            if dom(f,e):
                for v,c in M(f,e,False).items():
                    for w,d in lf.items(): out[merge(v,w)]-=c*d
        L[e]={p:c for p,c in out.items() if c}

    terms=[({(i,j,h):v for i,j,h,v in p},n) for p,n in L[be].items()]
    common={r:min(f.get(r,0) for f,n in terms)
            for r in set.union(*(set(f) for f,n in terms))}
    def factor(r):
        i,j,h=r
        return z**max(0,-i)-z**max(0,i)*Y**j*u**h
    def shift(f):
        return sum(min(0,r[0])*v for r,v in f.items())
    nz=min(shift(f) for f,n in terms)
    num=R.zero
    for f,n in terms:
        a=n*z**(shift(f)-nz)
        for r,v in common.items(): a*=factor(r)**(f.get(r,0)-v)
        num+=a
    den=z**max(0,-nz)
    num*=z**max(0,nz)
    for r,v in common.items():
        if v<0: den*=factor(r)**(-v)
        if v>0: num*=factor(r)**v

    # Five products from the integer difference certificate.
    G=(u*(1-y)*(1-z*u**3*y)*(1-z**2*u)
       +z*u**2*(1-u*y)*(1-z*u**2*y)*(1-z**2*u)
       +(1-u**2*y)*(1-z*u**3*y)*(1-z**2*u)
       +u*(1-z*y)*(1-z*u**3*y)*(1-z**2*u**2)
       +u**2*(1-z*y)*(1-z**2*u)*(1-z**2*u**3*y))
    D=(1-y*u)*(1-z*u)*(1-z**2*u**2)*(1-z*u**3*y)
    assert den and D and num*D==den*u*(1-y)*G
    print(("s >= "+str(B) if S.a else "s = "+str(S.b)),
          "states",len(states),"exact cross-product residual 0",flush=True)

for s in range(1,B): certify(Aff(0,s))
certify(Aff(1,0))

# Check cancellation of D and u(1-y) against the hook product separately.
# Pairs (a,b) encode numerator factors 1-u^a z^b.
for s in range(1,65):
    lam=(4,)+(3,)*(s-1)+(2,)
    hooks=Counter((h-j,1+sum(x>=j for x in lam[i+1:]))
                  for i,h in enumerate(lam) for j in range(1,h+1))
    hooks[0,s]+=1
    hooks.subtract([(1,s),(1,1),(2,2),(3,s+1)])
    hooks[0,1]-=sum(lam)
    expected=Counter((0,h) for h in range(1,s+1))
    expected.update((1,h) for h in range(2,s+1))
    expected.update((2,h+1) for h in range(2,s+1))
    expected[0,1]-=(s+2*(s-1)+3)
    assert hooks==expected
print("hook multiplicities agree for s=1..64")
```
