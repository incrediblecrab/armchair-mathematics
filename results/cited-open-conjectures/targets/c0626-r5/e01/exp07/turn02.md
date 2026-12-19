```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# First reduce the search without restricting the six vectors.
# M opposite pairs give floor(M/3) disjoint zero blocks of length 6.
# F correction triples give F zero blocks of length 3. If F>=1,
# the block subset lengths, in units of 3, cover [0,B] and total B.
# With B<k, the unused terms number >=3k+2=D(C_3^(r+1)).
# From 3k+2 unused terms Olson gives a block of length 3j, 1<=j<=k.
# If j+B>=k we are done; if j<=B+1 we can extend the interval.
# Thus B>=(k-2)/2 suffices throughout the iteration.
for m in (1,2,3,4,10,100):
    r,k=9*m+1,6*m+1
    # C <= 3F+12, and on each axis max(a,b)<=2, hence M>=3k-C.
    bounds=[F+2*(max(0,3*k-3*F-12)//3) for F in range(1,k+1)]
    print("m",m,"minimum guaranteed B for F>=1",min(bounds),
          "needed",3*m,flush=True)
    assert min(bounds)>=3*m

# Remaining search: F=0, so c is determined up to permutation by
# d (the number of missing axis terms): sum(c)=d+1, 5<=d<=11.
# Exhaust axis types up to negation/permutation; search concentrated
# projection constraints before trying scattered ones.
rng=np.random.default_rng(470730)
types=((0,0),(1,0),(1,1),(2,0),(2,1))
def shapes(d,r):
    def rec(i,left,row):
        if i==len(types):
            if not left and len(row)<=r:
                yield tuple(row)+((2,2),)*(r-len(row))
            return
        a,b=types[i]
        for n in range(min(left//(4-a-b),r-len(row))+1):
            yield from rec(i+1,left-n*(4-a-b),row+[(a,b)]*n)
    yield from rec(0,d,[])

def tables(c):
    H=np.array(list(product(*(range(x+1) for x in c))),dtype=np.int16)
    R=np.array(list(product(range(3),repeat=6)),dtype=np.int16)
    Z=(R@H.T)%3
    T={}
    for a,b in types+((2,2),):
        arr=[]
        for z in range(3):
            s=sorted({x+y for x in range(a+1) for y in range(b+1) if (x-y+z)%3==0})
            arr.append((s[0],s[-1],int(len(s)>1 and s[1]-s[0]==1)) if s else (1000,-1000,0))
        T[a,b]=np.array(arr,dtype=np.int16)[Z]
    return H,T

def hits(t,K):
    L,U,J=t.T
    return (L<=K)&(U>=K)&((J>0)|((K-L)%2==0))

for r in (10,19):
    for d in range(5,12):
        c=(2,)*(d-5)+(1,)*(11-d)
        H,T=tables(c)
        base=np.zeros((len(H),3),dtype=np.int32)
        base[:,:2]=H.sum(1)[:,None]
        K=2*r+1
        hist=Counter()
        winner=None
        objs=list(shapes(d,r))
        for sh in objs:
            for j in range(32):
                rows=rng.integers(729,size=r)
                free=np.array([ab==(2,2) for ab in sh])
                if j%4==0: rows[free]=0
                if j%4==1: rows[free]=int(rng.integers(729))
                if j%4==2: rows[rng.random(r)<.55]=0
                tot=base.copy()
                for ab,u in zip(sh,rows): tot+=T[ab][u]
                n=int(hits(tot,K).sum())
                if j>=24:  # adversarial row replacements, scored exactly
                    for i in rng.permutation(r):
                        trial=rng.integers(729,size=9)
                        trial[0]=rows[i]
                        options=tot[None,:,:]-T[sh[i]][rows[i]]+T[sh[i]][trial]
                        L,U,J=options.transpose(2,0,1)
                        scores=((L<=K)&(U>=K)&((J>0)|((K-L)%2==0))).sum(1)
                        best=int(scores.argmin())
                        rows[i]=trial[best]
                        tot=options[best]
                        n=int(scores[best])
                hist[n]+=1
                if winner is None or n<winner[0]:
                    winner=(n,sh,tuple(map(int,rows)))
                if n==0: break
            if winner[0]==0: break
        print("r,d",r,d,"shapes",len(objs),"tests",sum(hist.values()),
              "fewest successful profiles",winner[0],"frequency",hist[winner[0]],
              flush=True)
        if winner[0]<=2:
            print("  a,b rows",winner[1],"row codes (big-endian ternary)",winner[2],
                  "c",c,flush=True)
        if winner[0]==0: raise SystemExit
```
