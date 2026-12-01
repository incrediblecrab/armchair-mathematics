```python
from math import comb, gcd
from functools import lru_cache
from itertools import product
import random, time

@lru_cache(None)
def gb(n,k,q):
    if k==0 or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# r[i] = rank of a flat of type i.
# D[i,j] counts its subflats of type j; B=D^{-1} sums their Mobius numbers.
def geometry(r,q):
    D=[{j:gb(i,j,q) for j in range(i+1)} for i in range(r+1)]
    B=[{j:v*(-1)**(i-j)*q**comb(i-j,2) for j,v in d.items()} for i,d in enumerate(D)]
    return list(range(r+1)),D,B
def uniform(r,n):
    D=[{j:comb(i if i<r else n,j) for j in range(i)}|{i:1} for i in range(r+1)]
    B=[{j:v*(-1)**(i-j)*(comb(n-j-1,r-j-1) if i==r and j<i else 1)
        for j,v in d.items()} for i,d in enumerate(D)]
    return list(range(r+1)),D,B
def times(A,B):
    r,D,I=A; s,E,J=B; n=len(s)
    def mul(X,Y):
        return [{a*n+b:v*w for a,v in x.items() for b,w in y.items()} for x in X for y in Y]
    return [a+b for a in r for b in s],mul(D,E),mul(I,J)
def trunc(A,k):
    r,D,B=A
    if k==r[-1]:return A
    ids=[i for i,t in enumerate(r) if t<k]
    ids.append(len(r)-1); inv={a:i for i,a in enumerate(ids)}
    def sub(X):
        return [{inv[j]:v for j,v in X[i].items() if j in inv} for i in ids]
    DD,BB=sub(D),sub(B)
    z={len(ids)-1:1}
    for i,c in DD[-1].items():
        if i<len(ids)-1:
            for j,v in BB[i].items(): z[j]=z.get(j,0)-c*v
    BB[-1]=z
    return [r[i] for i in ids[:-1]]+[k],DD,BB
def chow(A):
    r,D,B=A; H=[]
    for i,row in enumerate(B):
        h=[abs(row[0])]+[0]*max(0,r[i]-1)
        diff=[0]*(len(h)+1)
        for j,v in row.items():
            d=r[i]-r[j]
            if d<2:continue
            for t,c in enumerate(H[j]):
                w=abs(v)*c;diff[t+1]+=w;diff[t+d]-=w
        z=0
        for t in range(len(h)): z+=diff[t];h[t]+=z
        H.append(h)
    return H[-1]
def gamma(h):
    a=h.copy();d=len(a)-1;g=[]
    for i in range(d//2+1):
        v=a[i];g.append(v)
        for j in range(d-2*i+1): a[j+i]-=v*comb(d-2*i,j)
    assert not any(a) and min(g)>=0
    return g
def rr(g):
    # For a squarefree polynomial, the Sturm sequence has a unit drop in
    # degree and positive leading coefficients iff all its roots are real.
    a=g[::-1]
    while a and not a[0]:a.pop(0)
    if len(a)<=2:return True
    b=[v*(len(a)-1-i) for i,v in enumerate(a[:-1])]
    while len(b)>1:
        h=a
        for _ in range(2):
            c=h[0]; h=[v*b[0]-(b[i]*c if i<len(b) else 0) for i,v in enumerate(h)][1:]
            t=gcd(*h) if h else 1
            if t>1:h=[v//t for v in h]
        if h[0]>=0:
            if h[0]==0:
                import sympy as sp
                p=sp.Poly.from_list(g[::-1],sp.Symbol('x'))
                return sum(k*f.count_roots(-sp.oo,0) for f,k in p.sqf_list()[1])==p.degree()
            return False
        a,b=b,[-v for v in h]
    return True
def factor(r):
    if random.randrange(2):
        q=random.choice([2,3,7,31,257,65537])
        return geometry(r,q),('PG',r,q)
    n=r+random.choice([0,1,3,10,200,10000])
    return uniform(r,n),('U',r,n)
random.seed(7300)
assert chow(uniform(3,4))==[3,11,3]
assert rr([1,4,3]) and not rr([1,1,1])
start=time.monotonic();n=0;best=(1e100,None)
while n<5000 and time.monotonic()-start<210:
    A,desc=factor(random.randrange(2,10))
    for j in range(random.randint(1,3)):
        R=random.randrange(1,8)
        C,cd=factor(R);A=times(A,C)
        k=random.randint(min(5,A[0][-1]),min(15,A[0][-1]))
        A=trunc(A,k);desc=('trunc',k,desc,cd)
        if k<5:continue
        h=chow(A);g=gamma(h);n+=1
        if not rr(g):
            print("COUNTEREXAMPLE:",desc,h,g,flush=True)
            raise SystemExit
        for i in range(1,len(g)-1):
            d=len(g)-1
            if g[i-1]*g[i+1]:
                margin=(g[i]**2*i*(d-i))/(g[i-1]*g[i+1]*(i+1)*(d-i+1))
                if margin<best[0]:best=(margin,(desc,g,i))
print('exactly real-rooted:',n,'closest Newton ratio:',best)
```
