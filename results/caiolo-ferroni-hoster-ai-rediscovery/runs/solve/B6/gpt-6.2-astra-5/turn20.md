```python
from math import comb, log, exp
from functools import lru_cache
import random, time

@lru_cache(None)
def splits(S):
    U=S; out=[]
    while U:
        out.append(U)
        U=(U-1)&S
    return tuple(out+[0])
@lru_cache(None)
def u(n):
    return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]

def bicircular(W,r):
    n=len(W); top=(1<<n)-1
    tree=[0]*(top+1); forest=[[1]]; edge=[0]*(top+1)
    for S in range(1,top+1):
        bit=S&-S; v=bit.bit_length()-1; R=S^bit; k=S.bit_count()
        edge[S]=edge[R]+sum(W[v][w] for w in range(n) if R>>w&1)
        if k==1:tree[S]=1
        else:tree[S]=sum(tree[A]*tree[S^A]*(edge[S]-edge[A]-edge[S^A]) for A in splits(R) if A)//(k-1)
        p=[0]*k
        for A in splits(R):
            a=tree[A|bit]; z=A.bit_count()
            for j,c in enumerate(forest[R^A]):p[z+j]+=a*c
        forest.append(p)
    G={}
    for S in range(top+1):
        k=S.bit_count()
        for j in (range(r-k) if S!=top else [0]):
            last=S==top; d=r if last else k+j
            if d==0:G[S,j]=[1];continue
            g=[0]*((d-last)//2+1)
            for A in splits(S):
                a=A.bit_count();weights=[0]*(d-a+1) if d>=a else []
                for f,c in enumerate(forest[S^A]):
                    if a+f>=d or not c:continue
                    for b in range(min(j,d-a-f-1)+1):weights[f+b]+=comb(j,b)*c
                for b,w in enumerate(weights):
                    if not w:continue
                    delta=d-a-b
                    for h,v in enumerate(u(delta-last)):
                        w1=w*v*(1 if delta%2 else -1)
                        for l,y in enumerate(G[A,b]):g[l+h]+=w1*y
            G[S,j]=g
    return G[top,0]
def criterion(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/(g[1]**2)
    if len(g)==4:
        d,c,b,a=g
        return (b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d)/(b*b*c*c)
    raise ValueError
rng=random.Random(8001); best=(2,None); start=time.time()
for it in range(5000):
    r=rng.choice([5,6,7,8]);n=rng.randrange(r,min(r+3,10))
    W=[[0]*n for _ in range(n)]
    choices=[0,0,1,2,2**rng.randrange(4,16),2**rng.randrange(16,60)]
    for i in range(n):
        for j in range(i):W[i][j]=W[j][i]=rng.choice(choices)
    g=bicircular(W,r); m=criterion(g)
    if m<best[0]:best=m,(r,W,g)
    if m<0 or time.time()-start>85:break
print(it,best)
```
