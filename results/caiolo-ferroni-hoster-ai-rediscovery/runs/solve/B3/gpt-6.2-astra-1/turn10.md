```python
from math import comb,log,exp
from functools import lru_cache as memo
import random,numpy as np
@memo(None)
def G(n,k,q):
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
# Flat types: rank, cardinality, numbers of contained flats (self included)
def base(r,n,q,m,l):
    return [(i,(i if i<r else n)*m+l if q==1 else (q**(i if i<r else n)-1)//(q-1)*m+l,
             {j:(comb(i if i<r else n,j) if q==1 else G(i if i<r else n,j,q)) for j in range(i)}|{i:1}) for i in range(r+1)]
def pack(rows,top,r):
    ids=sorted((s for s,c in rows[top][2].items() if c and rows[s][0]<r),key=lambda s:rows[s][0])+[top]
    ix={s:i for i,s in enumerate(ids)}
    return [(min(r,rows[s][0]),rows[s][1],{ix[t]:v for t,v in rows[s][2].items() if v and t in ix}) for s in ids]
def op(A,B,r,free):
    a=A[-1][0];rows={}
    if not free:
        for i,(d,n,X) in enumerate(A):
            for j,(e,m,Y) in enumerate(B):
                if d+e>=r and (i,j)!=(len(A)-1,len(B)-1):continue
                rows[i,j]=(d+e,n+m,{(k,l):u*v for k,u in X.items() for l,v in Y.items()})
        return pack(rows,(len(A)-1,len(B)-1),r)
    for i,(d,n,X) in enumerate(A[:-1]):
        for t in range(r-d):
            rows[i,t]=(d+t,n+t,{(k,l):u*comb(t,l) for k,u in X.items() for l in range(t+1)})
    span=[]
    for j,(e,m,Y) in enumerate(B):
        h=[comb(m,t) for t in range(r)]
        for k,v in Y.items():
            if k!=j:
                for t in range(r):h[t]-=v*span[k][t]
        span.append(h)
        if a+e>=r and j!=len(B)-1:continue
        X={('t',k):v for k,v in Y.items()}
        for i,(d,n,_) in enumerate(A[:-1]):
            z=A[-1][2][i]
            for t in range(r-d):
                c=sum(v*span[k][t] for k,v in Y.items() if t-B[k][0]<a-d)
                if c:X[i,t]=c*z
        rows['t',j]=a+e,A[-1][1]+m,X
    return pack(rows,('t',len(B)-1),r)
def calc(P):
    deg=P[-1][0];m=(deg-1)//2;fs=[]
    for i,(d,n,z) in enumerate(P):
        f=[int(d==0)]+[0]*m
        for j,c in z.items():
            if j==i:continue
            g=d-P[j][0];s=c if g%2 else -c;old=fs[j];su=0
            for t in range(m+1):
                su+=old[t]-(old[t-g-1] if t>g else 0)
                f[t]+=s*su
        fs.append(f)
    h=f[:]
    for j,c in P[-1][2].items():
        if j==len(P)-1:continue
        g=deg-P[j][0]
        for t in range(g,m+1):h[t]+=(-1)**g*c*fs[j][t-g]
    gam=[]
    for i,hi in enumerate(h):gam.append(hi-sum(a*comb(deg-1-2*j,i-j) for j,a in enumerate(gam)))
    return gam
def score(g):
    if len(g)==3:return (4*g[0]*g[2]-g[1]**2)/g[1]**2
    v=(log(g[0])-log(g[-1]))/(len(g)-1)
    roots=np.roots([exp(log(a)-log(g[0])+i*v) for i,a in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots):return max(abs(x.imag/x) for x in roots)
    roots=sorted(roots.real)
    return -min(1-y/x for x,y in zip(roots,roots[1:]))
best={};rng=random.Random(28629)
def gen(r,dep):
    q=rng.choice([1,1,2,5,29,1009]);m=rng.choice([1,1,1,10,10000]);l=rng.choice([0,0,0,10,10000])
    if dep==0 or r==1 or rng.randrange(4)==0:
        n=r+rng.choice([0,0,1,3,7]) if q!=1 else r+rng.choice([0,0,3,20,10000])
        return base(r,n,q,m,l),('b',r,n,q,m,l)
    a=rng.randrange(1,r);b=r-a+rng.choice([0,0,0,1,2])
    A,s=gen(a,dep-1);B,t=gen(b,dep-1);free=rng.randrange(3)
    return op(A,B,r,free),(r,free,s,t)
for it in range(12000):
    r=rng.choice([5,5,6,7,8,9,10,11,12])
    P,s=gen(r,3);g=calc(P);v=score(g)
    if r not in best or v>best[r][0]:best[r]=(v,s)
    if v>1e-5:
        print("hit",g,s,flush=True);break
print(best)
```

