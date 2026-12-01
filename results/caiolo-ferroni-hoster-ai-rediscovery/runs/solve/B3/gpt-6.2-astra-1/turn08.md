```python
from math import comb,log,exp,prod
from functools import lru_cache as memo
import random,numpy as np
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
# type = (rank, cardinality, subflat-counts including self)
def pg(n,q):
    return [(i,(q**i-1)//(q-1),{j:G(i,j,q) for j in range(i+1)}) for i in range(n+1)]
def un(n,r):
    return [(i,i if i<r else n,{j:comb(i if i<r else n,j) for j in range(i)}|{i:1}) for i in range(r+1)]
def tr(P,r):
    if r>=P[-1][0]:return P
    k=next(i for i,(d,n,z) in enumerate(P) if d>=r)
    return P[:k]+[(r,P[-1][1],{j:v for j,v in P[-1][2].items() if j<k}|{k:1})]
def inflate(P,m,l):
    return [(d,n*m+l,z) for d,n,z in P]
def combine(P,Q,r):
    ids=sorted((u+v,i,j) for i,(u,_,_) in enumerate(P) for j,(v,_,_) in enumerate(Q) if u+v<r)
    ids.append((r,len(P)-1,len(Q)-1))
    ix={(i,j):s for s,(_,i,j) in enumerate(ids)}
    return [(d,P[i][1]+Q[j][1],{ix[k,l]:x*y for k,x in P[i][2].items() for l,y in Q[j][2].items() if (k,l) in ix}) for d,i,j in ids]
def lift(P,k):
    r=P[-1][0]+k
    if r>=P[-1][1]:return un(P[-1][1],P[-1][1])
    sp=[];P2=un(r-1,r-1);ix={}; active=set()
    for i,(d,n,z) in enumerate(P):
        row=[comb(n,t) for t in range(r)]
        for j,c in z.items():
            if j!=i:
                for t,v in enumerate(sp[j]):row[t]-=v*c
        sp.append(row)
        if n<d+k:continue
        low={}
        for j,c in z.items():
            for t in range(min(r,P[j][0]+k)):
                if sp[j][t]:low[t]=low.get(t,0)+c*sp[j][t]
            if j in ix:low[ix[j]]=c
        ix[i]=len(P2);low[ix[i]]=1
        P2.append((d+k,n,low))
    # prune unused Boolean types and sort by rank
    ids=sorted(P2[-1][2],key=lambda i:(P2[i][0],i))
    idx={i:j for j,i in enumerate(ids)}
    return [(P2[i][0],P2[i][1],{idx[j]:v for j,v in P2[i][2].items() if j in idx}) for i in ids]
def calc(P):
    deg=P[-1][0]; m=(deg-1)//2; fs=[]
    for i,(d,n,z) in enumerate(P):
        f=[int(d==0)]+[0]*m
        for j,c in z.items():
            if j==i:continue
            g=d-P[j][0]; s=c if g%2 else -c; old=fs[j]; su=0
            for k in range(m+1):
                su+=old[k]-(old[k-g-1] if k>g else 0)
                f[k]+=s*su
        fs.append(f)
    h=f[:]
    for j,c in P[-1][2].items():
        if j==len(P)-1:continue
        g=deg-P[j][0]
        for k in range(g,m+1):h[k]+=(-1)**g*c*fs[j][k-g]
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
best={}
rng=random.Random(28629)
def gen(r,dep):
    q=rng.choice([2,5,29,1009]);u=rng.randrange(4)
    if dep==0 or r==1 or u==0:
        n=r+rng.randrange(4)
        return (tr(pg(n,q),r),('p',n,q,r)) if rng.randrange(3) else (un(max(r,q),r),('u',max(r,q),r))
    if u==1:
        a=rng.randrange(1,r);b=r-a+rng.randrange(3)
        P,s=gen(a,dep-1);Q,t=gen(b,dep-1)
        return combine(P,Q,r),(r,s,t)
    k=rng.randrange(1,r);P,s=gen(r-k,dep-1)
    l=rng.choice([k,2*k,q**2]); m=rng.choice([1,1,1,q,q**2])
    return lift(inflate(P,m,l),k),('lift',k,m,l,s)
for it in range(16000):
    r=rng.choice([5,6,7,8,9,10,11,12,13,14,15])
    P,s=gen(r,3);g=calc(P);v=score(g)
    if r not in best or v>best[r][0]:best[r]=(v,s)
    if v>1e-5:
        print("hit",g,s,flush=True);break
print(best)
```
