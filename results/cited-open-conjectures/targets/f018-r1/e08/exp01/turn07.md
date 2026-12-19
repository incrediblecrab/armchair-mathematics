```python
from collections import defaultdict
from fractions import Fraction
from itertools import permutations
from math import comb
from time import monotonic
import numpy as np

# Test whether the all-r prefix certificate retains the full c-binomial
# curvature. If it does, the bound is sharp as r,l,j increase on m=i=0.
words = (("", "a", "u", "au", "ut"), ("", "c", "s", "su"),
         ("", "a", "t", "c", "ca", "ct", "st"), ("", "a", "t", "st"))

def layers(powers):
    W = {(0,)*5: 1}
    for words1,p in zip(words,powers):
        ts = [tuple(w.count(v) for v in "acust") for w in words1]
        for _ in range(p):
            V = defaultdict(int)
            for x,w in W.items():
                for y in ts:
                    V[tuple(i+j for i,j in zip(x,y))] += w
            W = V
    S = defaultdict(lambda:defaultdict(list))
    for (i,k,l,m,h),val in W.items():
        S[i,m][k].append((l,h,val))
    return S,sum(W.values())

def check(powers):
    A,D,E,F = powers
    N = D+E
    slices,mass = layers(powers)
    # This bound covers every cumulative sum and both curvature multipliers.
    dtype = np.int64 if mass**2*(N+1)**2 < 2**63 else object
    groups=boxes=badN=badcap=0
    worst=None
    for (i,m),layer in slices.items():
        cap = min(N,N+F-m)
        for k in range(1,cap):
            if k-1 not in layer or k+1 not in layer:
                continue
            data = defaultdict(lambda:defaultdict(lambda:[0,0]))
            for off,shift,k1,k2 in ((0,0,k,k),(1,2,k-1,k+1)):
                for l1,h1,v in layer.get(k1,()):
                    for l2,h2,w in layer.get(k2,()):
                        dl,dh = l1-l2,h1-h2
                        point = (abs(dh+shift)//2,abs(dl-dh-shift)//2,
                                 abs(dl-shift)//2)
                        data[l1+l2,h1+h2][point][off]+=v*w
            for lh,bucket in data.items():
                if not any(w for v,w in bucket.values()):
                    continue
                groups+=1
                shape=tuple(max(q[j] for q in bucket)+1 for j in range(3))
                arr=np.zeros((2,)+shape,dtype=dtype)
                for q,vw in bucket.items():
                    arr[(slice(None),)+q]=vw
                for j in (1,2,3):
                    np.cumsum(arr,axis=j,out=arr)
                M,L=arr
                mask=L>0
                boxes+=int(mask.sum())
                for captest in (0,1):
                    n=cap if captest else N
                    n1,d1=(k+1)*(n-k+1),k*(n-k)
                    fails=int(np.count_nonzero(M*d1<L*n1))
                    if captest: badcap+=fails
                    else: badN+=fails
                # Exact minimum plain prefix ratio, independent of r.
                if worst is None:
                    q=tuple(map(int,np.argwhere(mask)[0]))
                    worst=(int(M[q]),int(L[q]),(i,k,m),lh,q)
                # Cross-products here may exceed 64 bits.
                for v,w in zip(M[mask].tolist(),L[mask].tolist()):
                    if v*worst[1]<w*worst[0]:
                        worst=(v,w,(i,k,m),lh,None)
                if worst[-1] is None:
                    for q in zip(*np.nonzero(mask)):
                        if int(M[q])*worst[1]==int(L[q])*worst[0]:
                            worst=(*worst[:-1],tuple(map(int,q)))
                            break
    ratio=Fraction(*worst[:2])
    sharp=Fraction((N//2+1)*(N-N//2+1),(N//2)*(N-N//2))
    print("powers",powers,"groups,positive boxes,N-fail,cap-fail",
          groups,boxes,badN,badcap,"min prefix ratio",ratio,
          "unmarked sharp upper bound",sharp,"witness",worst[2:],flush=True)
    return badN,badcap,ratio,sharp

cases=[(1,3,2,1),(2,1,3,2),(1,5,4,2),(3,2,5,1),(0,5,7,1),
       (2,4,7,1),(3,2,8,1),(1,8,2,3),(2,6,3,0),(1,5,5,1)]
cases+=list(permutations((1,2,3,4)))
start=monotonic()
cert=[]
for case in cases:
    if monotonic()-start>233:
        break
    n,c,lb,ub=check(case)
    if n==0:
        cert.append(case)
    assert lb<=ub
print("powers retaining the binom(D+E,k) bound at every prefix:",cert)
```

