```python
# Elongation exposes structure that parallel extensions conceal: if k ranks
# are added, sets of old nullity < k become Boolean flats, and old flats of
# nullity >= k remain flats. Count the new Boolean flats by size and old
# closure, without enumerating the ground set.
import math, random, numpy as np
from math import comb
from functools import lru_cache

@lru_cache(None)
def Q(n,j,q):
    if not 0<=j<=n:return 0
    return 1 if j in (0,n) else Q(n-1,j-1,q)+q**j*Q(n-1,j,q)
def base(r,q,kind):
    if kind=='U':
        return list(range(r+1)),list(range(r))+[q],[[comb(q if i==r and j<r else i,j) for j in range(i+1)] for i in range(r+1)]
    n=[0]+[(q**i-1)//(q-1) if kind=='P' else q**(i-1) for i in range(1,r+1)]
    Z=[[Q(i,j,q) if kind=='P' else (1 if j==0 else q**(i-j)*Q(i-1,j-1,q))
        for j in range(i+1)] for i in range(r+1)]
    return list(range(r+1)),n,Z
def trunc(A,d):
    r,n,Z=A
    if r[-1]<=d:return A
    I=[i for i,t in enumerate(r) if t<d]+[len(r)-1]
    return [r[i] for i in I[:-1]]+[d],[n[i] for i in I],[[Z[i][j] for j in I if j<=i] for i in I]
def prod(A,B):
    r,n,Z=A;s,m,Y=B
    ix=sorted([(i,j) for i in range(len(r)) for j in range(len(s))],key=lambda p:r[p[0]]+s[p[1]])
    return ([r[i]+s[j] for i,j in ix],[n[i]+m[j] for i,j in ix],
            [[Z[i][a]*Y[j][b] if a<=i and b<=j else 0 for a,b in ix[:h+1]] for h,(i,j) in enumerate(ix)])
def elong(A,k,copies,loops):
    r,n,Z=A;n=[v*copies+loops for v in n]
    k=min(k,n[-1]-r[-1])
    if not k:return r,n,Z
    d=r[-1]+k
    def choose(n,i):return comb(n,i) if n>=i else 0
    # S[i][j]: j-element sets spanning a particular old flat i.
    # B[i][j]: j-element subsets in i becoming Boolean flats by nullity < k.
    S=[];B=[]
    for i,t in enumerate(r):
        row=[choose(n[i],j) for j in range(d)]
        for a,w in enumerate(Z[i][:-1]):
            if w:
                for j,u in enumerate(S[a]):
                    row[j]-=w*u
        S.append(row)
        b=[0]*d
        for a,w in enumerate(Z[i]):
            if w:
                for j in range(r[a],min(r[a]+k,d)):b[j]+=w*S[a][j]
        B.append(b)
    ix=sorted([(j,-1) for j,v in enumerate(B[-1]) if v]+[(t+k,i) for i,t in enumerate(r) if n[i]-t>=k])
    def count(t,i,u,j):
        if i==-1:return 0 if j!=-1 else choose(t,u)
        if j==-1:return B[i][u]
        return Z[i][j] if j<=i else 0
    return ([t for t,i in ix],[t if i==-1 else n[i] for t,i in ix],
            [[count(t,i,u,j) for u,j in ix[:h+1]] for h,(t,i) in enumerate(ix)])
def calc(A):
    r,n,Z=A; fs=[[1]]
    for i in range(1,len(r)):
        t=r[i]; D=[0]*(t+2);h=[0]*(t+1)
        for j,c in enumerate(Z[i][:-1]):
            if not c:continue
            d=t-r[j];w=(-1)**(d+1)*c
            for a,x in enumerate(fs[j]):
                y=w*x;D[a]+=y;D[a+d+1]-=y
                if i==len(r)-1:h[a+d]-=y
        s=0;f=[]
        for v in D[:-1]:s+=v;f.append(s)
        fs.append(f)
    h=[a+b for a,b in zip(h,f)][:-1]
    assert h==h[::-1]
    g=[]; d=len(h)-1
    for j in range(d//2+1):
        g.append(h[j]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return h,g
def score(g):
    L=list(map(math.log,g));d=len(L)-1;s=(L[0]-L[-1])/d
    z=np.roots([math.exp(L[j]-L[0]+s*j) for j in range(d,-1,-1)])
    if max(abs(z.imag)/abs(z))>1.e-7:return -1
    a=sorted(-z.real)
    return min(math.log(v/u) for u,v in zip(a,a[1:]))
rng=random.Random(3107); best=None; num=0
for it in range(4500):
    r=rng.randint(3,19);q=rng.choice([2,5,13,101,1009]);kind=rng.choice('PPAAU')
    if kind=='U':q=rng.choice([r,r+2,2*r,10**5])
    A=base(r,q,kind);desc=[(kind,r,q)]
    if rng.random()<.30:
        s=rng.randint(1,5);n=rng.choice([s,2*s,10**4])
        A=prod(A,base(s,n,'U'));desc.append(('+U',s,n))
    for j in range(rng.randint(1,3)):
        k=rng.randint(1,7); c=rng.choice([1,1,2,9,10**3,10**8]);l=rng.choice([0,0,k,k+1,333,10**7])
        A=elong(A,k,c,l); desc.append(('E',k,c,l))
        d=rng.randint(max(5,A[0][-1]-6),max(5,A[0][-1]))
        A=trunc(A,d);desc.append(('T',d))
    if A[0][-1]<5:continue
    h,g=calc(A);v=score(g);num+=1
    if best is None or v<best[0]:best=v,desc,g
    if v<0:break
print("Screens:",num,"best:",best[:2])
if best[0]<0:print("Gamma:",best[-1])
```
