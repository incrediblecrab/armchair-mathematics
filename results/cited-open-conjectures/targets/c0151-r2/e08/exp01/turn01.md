```python
from fractions import Fraction as F
from itertools import combinations
import numpy as np

def score(n, B1, B2, B3, B4, T3, T4):
    # Return 16*n^6 times (squared norm - 9/16).
    return (16*(n*n-B1)*n**4 - 9*n**6
            -128*(T3*n**3-2*B3*n*n+B1*B2*n)
            +256*(T4*n*n-2*B4*n+B2*B2))

def parts():
    count = failures = ties = 0
    best = None
    first = None
    for n in range(4, 97):
        for a in range(1,n//4+1):
            for b in range(a,(n-a)//3+1):
                for c in range(b,(n-a-b)//2+1):
                    w=(a,b,c,n-a-b-c)
                    t2=sum(x*x for x in w)
                    if 16*t2>7*n*n: continue
                    t3,t4,t5=(sum(x**j for x in w) for j in (3,4,5))
                    q=score(n,t2,t3,t4,t5,t3,t4)
                    count+=1
                    failures+=q>0
                    ties+=q==0
                    if q>0 and first is None: first=w
                    if a!=w[-1] and (best is None or q*best[1]**6>best[0]*n**6):
                        best=(q,n,w)
    print("four parts: eligible, failures, ties, first:",count,failures,ties,first)
    q,n,w=best
    print("max unbalanced excess",F(q,16*n**6),w)

parts()
pairs=list(combinations(range(9),2))
B=np.array([[int(bool(set(u)&set(v))) for v in pairs] for u in pairs],dtype=np.int64)
rng=np.random.default_rng(20261203)
kcount=kfail=0
best=None
for batch in range(160):
    W=rng.integers(1,4,(96,36))
    for j,w in enumerate(W):
        pts=rng.permutation(9)
        def ix(i,k): return pairs.index(tuple(sorted((pts[i],pts[k]))))
        mode=batch%5
        if mode==0:
            w+=rng.multinomial(72,rng.dirichlet(np.full(36,.15)))
        elif mode==1:
            w[[ix(0,1),ix(2,3),ix(4,5),ix(6,7)]]+=rng.integers(1,31,4)
        elif mode==2:
            ids=[ix(i,(i+1)%5) for i in range(5)]+[ix(5,6),ix(7,8)]
            w[ids]+=rng.integers(1,18,7)
        elif mode==3:
            ids=[ix(i,(i+1)%9) for i in range(9)]
            w[ids]+=rng.integers(1,14,9)
        else:
            w+=rng.integers(0,3,36)
    N=W.sum(1)
    d=W@B
    h=(W*d)@B
    B1=(W*d).sum(1)
    B2=(W*d*d).sum(1)
    B3=(W*d*h).sum(1)
    B4=(W*h*h).sum(1)
    C=(B[None,:,:]*W[:,None,:])@B
    U=W[:,:,None]*W[:,None,:]*C
    T3=(U*B).sum((1,2))
    T4=(U*C).sum((1,2))
    for j in np.flatnonzero(16*B1<=7*N*N):
        v=[int(x[j]) for x in (N,B1,B2,B3,B4,T3,T4)]
        n=v[0]
        q=score(*v)
        kcount+=1
        kfail+=q>0
        if best is None or q*best[1]**6>best[0]*n**6:
            best=q,n,W[j].tolist(),v[1]
print("KG eligible, failures:",kcount,kfail)
if best:
    q,n,w,b1=best
    print("max KG excess",F(q,16*n**6),"density",1-F(b1,n*n),"weights",w)
```
