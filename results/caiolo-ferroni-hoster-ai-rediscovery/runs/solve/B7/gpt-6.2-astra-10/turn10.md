```python
from math import comb,log,exp
from functools import lru_cache
import random,numpy as np
from sympy import Poly,symbols
x=symbols('x')
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Tables (rank, size of flat, strict lower-flat counts) for SIMPLE input.
def base(k,r,v):
    C=[]
    for i in range(r+1):
        if k=='P':D={j:Q(i,j,v) for j in range(i)};n=(v**i-1)//(v-1)
        elif k=='A':
            D=({0:1}|{j:v**(i-j)*Q(i-1,j-1,v) for j in range(1,i)}) if i else {};n=v**(i-1) if i else 0
        else:n=v if i==r else i;D={j:comb(n,j) for j in range(i)}
        C.append((i,n,D))
    return C
def prod(A,B):
    C=[]
    for i,(r,n,D) in enumerate(A):
        for j,(s,m,E) in enumerate(B):
            C.append((r+s,n+m,{u*len(B)+v:a*b for u,a in (D|{i:1}).items() for v,b in (E|{j:1}).items() if (u,v)!=(i,j)}))
    return C
def trunc(A,r):
    if r>=A[-1][0]:return A
    I=[i for i,(s,n,_) in enumerate(A) if s<r]+[len(A)-1]
    ids={i:j for j,i in enumerate(I)}
    return [(min(A[i][0],r),A[i][1],{ids[k]:v for k,v in A[i][2].items() if k in ids}) for i in I]
def elong(A,k):
    # Union with U(k,n).  A subset is a new flat iff old nullity < k
    # or it is an old flat with old nullity >= k.
    R,N,_=A[-1]; L=min(R+k,N)
    if L==N:return base('U',N,N)
    # P[i][j] counts j-element subsets spanning old flat of type i.
    P=[]; B=base('U',L-1,L-1); ids={}
    for i,(r,n,D) in enumerate(A):
        p={j:comb(n,j)-sum(m*P[t].get(j,0) for t,m in D.items()) for j in range(r,min(L-1,n,r+k-1)+1)}
        # For counts of spanning sets with nullity<k, subtraction also
        # needs lower-flat spanning counts of high nullity. Instead
        # store spanning numbers for *all* j up to L-1.
        p={j:comb(n,j)-sum(m*P[t].get(j,0) for t,m in D.items()) for j in range(r,min(L-1,n)+1)}
        P.append(p)
        if n-r<=k:continue
        dd={};lo=D|{i:1}
        for t,m in lo.items():
            s,z,_=A[t]
            for j,c in P[t].items():
                if j-s<k and c:dd[j]=dd.get(j,0)+m*c
            if z-s==k:dd[z]=dd.get(z,0)+m
            if t!=i and t in ids:dd[ids[t]]=m
        ids[i]=len(B);B.append((r+k,n,dd))
    return B

def calc(A):
    fs=[]
    for i,(r,n,D) in enumerate(A):
        if not r:fs.append([1]);continue
        f=[0]*(r+1);h=[0]*(r+1)
        for k,m in D.items():
            d=r-A[k][0];m*=(-1)**d
            for j,c in enumerate(fs[k]):
                z=m*c;f[j]-=z
                if j+d+1<=r:f[j+d+1]+=z
                if i==len(A)-1:h[j+d]+=z
        for j in range(r):f[j+1]+=f[j]
        fs.append(f)
    h=[a+b for a,b in zip(f,h)][:-1]
    d=r-1;p=h[:];g=[]
    for i in range(d//2+1):
        a=p[i];g.append(a)
        for j in range(d-2*i+1):p[i+j]-=a*comb(d-2*i,j)
    assert not any(p) and min(g)>0
    return h,g
def test(g):
    d=len(g)-1
    if d<2:return True,1.
    z=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*z) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if all(v.imag==0 and v.real<0 for v in rr):
        rr=sorted(-float(v.real)*exp(z) for v in rr)
        ok=True
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            n,v=(-((a*b)**0.5)).as_integer_ratio()
            if (-1)**j*sum(c*n**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True,min((b-a)/b for a,b in zip(rr,rr[1:]))
    p=Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d,0.
rng=random.Random(137624);best=(1,None);ntest=0
for _ in range(2500):
    def geom(d):
        k=rng.choice('UPA');v=d+rng.choice([1,4,30,10**5]) if k=='U' else rng.choice([2,4,17,257])
        return (k,d,v),base(k,d,v)
    u,A=geom(rng.randint(2,7));desc=[u]
    for j in range(rng.randint(2,5)):
        op=rng.choice('STEEE')
        if op=='T' or A[-1][0]>13:
            r=rng.randint(2,max(2,A[-1][0]-1));A=trunc(A,r);desc.append(('T',r))
        elif op=='S':
            u,B=geom(rng.randint(2,5));A=prod(A,B);desc.append(('S',u))
        else:
            k=rng.randint(1,5);A=elong(A,k);desc.append(('E',k))
    if A[-1][0]<5:continue
    h,g=calc(A);ok,gap=test(g);ntest+=1
    if not ok:print("HIT",desc,h,g);break
    if gap<best[0]:best=(gap,(desc,g))
else:print(ntest,"exact checks for elongations/products/truncations passed; closest",best)
```

