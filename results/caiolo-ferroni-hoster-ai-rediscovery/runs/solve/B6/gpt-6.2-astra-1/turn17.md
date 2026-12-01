```python
from math import comb
from itertools import permutations
from collections import defaultdict

# Verify the coatom reduction behind the paving case directly on descent sets.
def flagh_uniform(r,n):
    b=[]
    for mask in range(1<<(r-1)):
        m=mask
        f=1
        ranks=[i+1 for i in range(r-1) if m>>i&1]
        for j,k in zip([0]+ranks,ranks):f*=comb(n-j,k-j)
        j=mask
        while j:
            j=(j-1)&mask
            f-=b[j]
        b.append(f)
    return b

def g_from_b(b,r,aug):
    g=[0]*((r if aug else r-1)//2+1)
    for S in range(1<<(r-1 if aug else r-2)):
        if S & (S<<1):continue
        g[S.bit_count()]+=b[(1<<(r-1))-1-S]
    return g

for r in range(4,9):
    n=r+3
    # Matroid with one rank-(r-1) constraint on s points, uniform otherwise.
    s=n-1
    hs=[s]+[r-1]*(comb(n,r-1)-comb(s,r-1))
    bu=flagh_uniform(r-1,n)
    bc=defaultdict(list)
    for j in set(hs):bc[j]=flagh_uniform(r-1,j)
    a=[sum(hs.count(j)*bc[j][i] for j in set(hs))-v for i,v in enumerate(bu)]
    h=g_from_b(bu+a,r,False)
    w=[sum(comb(j-1-k,r-2-k) for j in hs)-comb(n-1-k,r-2-k) for k in range(r-1)]
    val=[0]*len(h)
    for p in permutations(range(r-1)):
        D=sum(1<<j for j in range(r-2) if p[j]>p[j+1])
        if not (D&(D<<1)):val[D.bit_count()]+=w[p[0]]
    assert min(w)>0 and h==val
    print(r,"gamma",h,"weights",w)
```
