```python
from itertools import combinations
from collections import Counter
import numpy as np

# Around the annulus, link 2i joins A_i to B_i and link 2i+1 joins
# A_(i+1) to B_i. Square trace coordinates below are opposite-pair deficits.
links = [(a, i) for i in range(4) for a in (i, (i+1)%4)]
traces = [(0,0), (1,0), (0,1)]
def words(k):
    def rec(t):
        if len(t)==8:
            if k <= t[-1]+t[0] <= k+1:
                yield tuple(t)
        else:
            for a in (k-t[-1], k+1-t[-1]):
                if 0 <= a <= k:
                    yield from rec(t+[a])
    for a in range(k+1):
        yield from rec([a])

def girth(k, bands):
    n = 4*(1+len(bands))
    d = np.full((2*n,2*n), 100000, dtype=np.int32)
    np.fill_diagonal(d, 0)
    def edge(a,b,length):
        for t in (0,1):
            i,j=2*a+t,2*b+(t^(length%2))
            d[i,j]=d[j,i]=min(length,d[i,j])
    for j in range(len(bands)+1):
        for i in range(4):
            edge(4*j+i,4*j+(i+1)%4,1)
    for j,ps in enumerate(bands):
        for (a,b),p in zip(links,ps):
            for l in (2*p+1, 2*(k+1-p)):
                edge(4*j+a,4*j+4+b,l)
    for j in range(2*n):
        np.minimum(d,d[:,j,None]+d[j,None,:],out=d)
    return int(np.diag(d[::2,1::2]).min())

def profiles(k):
    # Enumerate (2k+1:k) colorings of B, modulo palette permutations on A.
    # Each coloring is an integral vector of the 7x7 square-pair pattern masses.
    N=2*k+1
    full=(1<<N)-1
    sets=[sum(1<<j for j in c) for c in combinations(range(N),k)]
    nbr={s:[(full^s)^(1<<j) for j in range(N) if ((full^s)>>j)&1] for s in sets}
    Bs=[[] for _ in traces]
    for b0 in sets:
        for b1 in nbr[b0]:
            for b2 in nbr[b1]:
                for b3 in nbr[b0] if b0==b2 else (b1,):
                    tr=(k-(b0&b2).bit_count(), k-(b1&b3).bit_count())
                    Bs[traces.index(tr)].append((b0,b1,b2,b3))
    ans={}
    for x in range(3):
        A=Bs[x][0]  # The seven trace class sizes determine A up to renaming.
        for y in range(3):
            z={tuple((A[a]&B[b]).bit_count() for a,b in links) for B in Bs[y]}
            ans[x,y]=np.array(sorted(z),dtype=np.int16)
    return ans

for k in range(2,7):
    Z=profiles(k)
    W=list(words(k))
    G=Counter()
    relations={}
    for p in W:
        g=girth(k,[p])
        G[g]+=1
        if g<2*k+3: continue
        pvec=np.array(p)
        R=tuple(sum(1<<y for y in range(3)
                    if np.any(np.all((pvec-1<=Z[x,y])&(Z[x,y]<=pvec),axis=1)))
                for x in range(3))
        relations.setdefault(R,[]).append(p)
    # First project each band to either boundary, then match the common
    # square. A missing integral match is a lead, not fractional infeasibility.
    failures=0
    pairlead=None
    for R,wr in relations.items():
        right=R[0]|R[1]|R[2]
        for S,ws in relations.items():
            left=sum(1<<i for i in range(3) if S[i])
            if not right&left:
                failures+=len(wr)*len(ws)
                if pairlead is None:
                    pairlead=(wr[0],ws[0],girth(k,[wr[0],ws[0]]))
    # For arbitrary chain length: transitions on subsets of possible traces.
    q=[7]; witness={7:[]}
    for t in q:
        for R,wr in relations.items():
            u=0
            for i in range(3):
                if t>>i&1: u|=R[i]
            if u not in witness:
                witness[u]=witness[t]+[wr[0]]
                q.append(u)
    print("k",k,"triangle-filtered",len(W),"odd-girth histogram",dict(sorted(G.items())),
          "integral relations",[(r,len(v)) for r,v in relations.items()],
          "two-band misses",failures,"example",pairlead,
          "reachable trace masks",q,"shortest dead chain",witness.get(0),flush=True)
```
