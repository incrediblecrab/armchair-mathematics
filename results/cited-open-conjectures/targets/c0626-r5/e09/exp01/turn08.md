```python
import itertools as I
from collections import Counter
import numpy as np

def labels(text):
    # The first six positive barycentric columns are the affine basis.
    # Dropping coordinate 0 identifies the affine hyperplane with C_8^5.
    return np.array([[0]*5]+np.eye(5,dtype=int).tolist()+
                    [[-int(s[i])%8 for i in range(1,6)] for s in text.split()])

cases=[
    (labels("710070 701070 700170 700071"),(5,9)),
    (labels("071007 070107 170007 070017"),(8,9))
]
def layer(P,cap,k):
    a=np.zeros((k+1,)+(8,)*5,dtype=bool)
    a[(0,)*6]=True
    for p,c in zip(P,cap):
        for _ in range(c):
            shifted=np.roll(a[:-1],tuple(map(int,p)),axis=(1,2,3,4,5))
            a[1:] |= shifted
    return a[k]
for id,(P,med) in enumerate(cases):
    pairs={}
    for i,j in I.combinations(range(10),2):
        pairs.setdefault(tuple((P[i]+P[j])%8),[]).append((i,j))
    print("case",id,"common-sum matching",[(u,v) for u,v in pairs.items() if len(v)==5])
    for low in [-1]+list(range(10)):
        cap=[7-(i==low) for i in range(10)]
        L=layer(P,cap,39)
        holes=np.argwhere(~L)
        print("low",low,"39-layer size",int(L.sum()),"holes",
              holes[:4].tolist(),"hits on each medium's 32 possible 4+4 targets",
              [sum(bool(L[tuple((-P[m]+4*np.array(t))%8)]) for t in I.product(range(2),repeat=5)) for m in med])
```

