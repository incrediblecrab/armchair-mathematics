```python
from collections import Counter
from functools import cache
from itertools import accumulate, product
import sympy as S
from sympy.polys.rings import ring

R,z,u,Y = ring("z,u,Y", S.ZZ)
s = 20  # Y=z^s: all exponent differences are constant or s+constant.
alpha=(s+2,s+1,s,0)
beta=(s+1,s+1,s,1)

def dom(a,b):
    return all(x>=y for x,y in zip(accumulate(a),accumulate(b)))

def key(f):
    return tuple(sorted((a,b,c,v) for (a,b,c),v in f.items() if v))

def fac(i,j):
    b=int(i>s//2)
    return (i-b*s,b,j)  # factor 1-z^a Y^b u^c

@cache
def merge(x,y):
    f=Counter({(a,b,c):v for a,b,c,v in x})
    f.update({(a,b,c):v for a,b,c,v in y})
    return key(f)

@cache
def M(e,w,W):
    if not dom(e,w): return {}
    if e==w: return {():1}
    excess=w[-1]-e[-1]
    assert excess in (0,1)
    out=Counter()
    for r in (range(len(e)-1) if excess else [-1]):
        f=list(e[:-1]); factors=Counter()
        if r>=0:
            f[r]-=1
            if f[r]<e[r+1] or not dom(f,w[:-1]): continue
            for l in range(len(e)-r-1):
                A=max(1,e[r]-e[r+l])
                B=e[r]-e[r+l+1]-1
                if A>B: continue
                for i,j,v in ((A-1,l+1,1),(B+1,l,1),
                              (B,l+1,-1),(A,l,-1)):
                    if not W or j==0:
                        factors[fac(i,j)]+=v
        for p,c in M(tuple(f),w[:-1],W).items():
            out[merge(p,key(factors))]+=c
    return {p:c for p,c in out.items() if c}

states=[]
for bits in product(range(2),repeat=3):
    b=(0,)+bits+(0,)
    e=tuple(alpha[i]+b[i]-b[i+1] for i in range(4))
    if min(e)>=0 and all(i>=j for i,j in zip(e,e[1:])): states.append(e)
L={}
for e in sorted(states,reverse=True):
    out=Counter(M(alpha,e,True))
    for f,lf in L.items():
        if dom(f,e):
            for v,c in M(f,e,False).items():
                for w,d in lf.items(): out[merge(v,w)]-=c*d
    L[e]={p:c for p,c in out.items() if c}

# Clear common denominators without expanding any rational intermediate.
terms=[({(a,b,c):v for a,b,c,v in p},n) for p,n in L[beta].items()]
common={r:min(f.get(r,0) for f,n in terms)
        for r in set.union(*(set(f) for f,n in terms))}
def factor(r):
    a,b,c=r
    return z**max(0,-a)-z**max(0,a)*Y**b*u**c

def zpow(f):
    return sum(min(0,r[0])*v for r,v in f.items())

nz=min(zpow(f) for f,n in terms)
num=R.zero
for f,n in terms:
    v=n*z**(zpow(f)-nz)
    for r,m in common.items():
        v*=factor(r)**(f.get(r,0)-m)
    num+=v
den=z**max(0,-nz)
num*=z**max(0,nz)
for r,m in common.items():
    if m<0: den*=factor(r)**(-m)
    if m>0: num*=factor(r)**m
g=num.gcd(den)
num,den=num.exquo(g),den.exquo(g)
print("state count, branch product count:",len(states),len(terms))
print("L numerator factorization:",S.factor(num.as_expr()),flush=True)
print("L denominator factorization:",S.factor(den.as_expr()),flush=True)
```
