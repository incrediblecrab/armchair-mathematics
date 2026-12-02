```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import gcd, comb
from time import monotonic
import numpy as np

# Exhaust the three-positive-shift cap family. A box is discarded only if
# empty by length or certified for all column residues. Split otherwise.
V = np.array([(1,)+x for x in product(range(3), repeat=4)], dtype=int)
W = np.stack([np.roll(V,j,axis=1) for j in range(3)],axis=1)
ts = list(product(range(3),repeat=3))
R = (-np.einsum("dj,vji->dvi",np.array(ts),W)) % 3
nz = R != 0
near = nz.sum(axis=2)
par = (15 - np.array([sum(t) for t in ts])[:,None] - near) % 2
def mask(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
allv = (1<<81)-1
zmask = [mask(V[:,i]==0) for i in range(5)]
cells = []
for a in product(range(3),repeat=5):
    ok = (nz<=np.array(a)).all(axis=2) & (
        (par==0) | (nz & (np.array(a)==2)).any(axis=2))
    arr = ok.reshape(3,3,3,81)
    for i in range(3):
        arr = np.logical_or.accumulate(arr,axis=i)
    # A working nonempty block move has D<=6s, C>=s, C+D<=12s,
    # for s=q/3. Every admissible complete profile has 2M-L>=6s-2.
    for b,row in zip(ts,arr.reshape(27,81)):
        cells.append((a+b,allv^mask(row)))

def ways(q,d,z):
    if not 0<=z<=d*(q-1):
        return 0
    return sum((-1)**i*comb(d,i)*comb(z-i*q+d-1,d-1)
               for i in range(min(d,z//q)+1))

def sweep(q,seconds):
    start=monotonic()
    s,h,L,N=q//3,q//2,5*q,10*q-5
    totals=Counter()
    witness_gap=None
    xfull=(1<<(h+1))-1
    x0=sum(1<<x for x in range(0,h+1,3))
    x1=xfull^x0
    H=[(q-gcd(d,q))//2 for d in range(q)]
    cover=[]
    for d in range(q):
        bins=[0]*(h+1)
        for x in range(h+1):
            bins[min(d*x%q,-d*x%q)] |= 1<<x
        for i in range(1,h+1):
            bins[i] |= bins[i-1]
        cover.append(bins)

    @lru_cache(maxsize=60000)
    def threshold(M,pivot,thin,second):
        # Column j has coefficient 1 at its pivot. Expose one additional
        # coefficient x at the thinnest nonpivot coordinate. For every other
        # coordinate the nearest lift costs at most H[d]. Two pivot lifts
        # of opposite parity allow completing to odd total length.
        seen=0
        t0=t1=q
        for d in range(q-pivot,pivot+1):
            if H[d]>second:
                continue
            lim=min(L-d,2*M+d-L)
            u=min(h,thin,lim-max(d,q-d)-3*H[d])
            if u<0:
                continue
            seen |= cover[d][u]
            if t0==q and seen&x0==x0:
                t0=d
            if t1==q and seen&x1==x1:
                t1=d
            if seen==xfull:
                break
        return t0,t1

    def audit(lo,hi,bad):
        nonlocal witness_gap
        totals["nodes"]+=1
        if totals["nodes"]%256==0 and monotonic()-start>seconds:
            return False
        low=2*sum(lo[:5])+sum(lo[5:])
        high=2*sum(hi[:5])+sum(hi[5:])
        if low>N or high<N:
            return True
        if not bad:
            totals["block boxes"]+=1
            return True
        weights=(2,2,2,2,2,1,1,1)
        lo,hi=tuple(max(x,y-(high-N)//w) for x,y,w in zip(lo,hi,weights)),tuple(
            min(y,x+(N-low)//w) for x,y,w in zip(lo,hi,weights))
        if any(x>y for x,y in zip(lo,hi)):
            return True
        M=max(sum(lo[:5]),(N-sum(hi[5:])+1)//2)
        Pmin=max(sum(lo[5:]),N-2*sum(hi[:5]))
        # Write t_i=q-1-m_i, T=sum(t_i). Sum P=5+2T implies that
        # P_j>2t_j for some pivot. If all axes have cap >=h and T<=q-1,
        # take d=t_j+1<=h on this pivot. D<=4h+q-d; both interval
        # inequalities follow, regardless of the four other coefficients.
        if min(lo[:5])>=h and 5*(q-1)-M<=q-1:
            totals["pivot boxes"]+=1
            return True
        options=[]
        for j in range(3):
            i,k,*_=sorted((i for i in range(5) if i!=j),key=lambda i:lo[i])
            t0,t1=threshold(M,lo[j],lo[i],lo[k])
            Z=zmask[(i-j)%5]
            options.append([(Z,min(hi[5+j],t0-1)),
                            (allv^Z,min(hi[5+j],t1-1))])
        remain=0
        for pat in product(*options):
            u,v,w=(p[1] for p in pat)
            if (u+v+w>=Pmin and u>=lo[5] and v>=lo[6] and w>=lo[7]):
                remain |= bad & pat[0][0] & pat[1][0] & pat[2][0]
        if not remain:
            totals["adaptive-column boxes"]+=1
            return True
        j=max(range(8),key=lambda j:hi[j]-lo[j])
        if lo[j]==hi[j]:
            if 2*sum(lo[:5])+sum(lo[5:])!=N:
                return True
            witness_gap=(lo,[V[i].tolist() for i in range(81) if remain>>i&1][:3])
            return False
        mid=(hi[j]+lo[j])//2
        return (audit(lo,hi[:j]+(mid,)+hi[j+1:],remain)
                and audit(lo[:j]+(mid+1,)+lo[j+1:],hi,remain))

    complete=True
    for coarse,bad in cells:
        lo=tuple(s*x for x in coarse)
        hi=tuple(x+s-1 for x in lo)
        if not audit(lo,hi,bad):
            complete=False
            break
    n=sum(ways(q,5,M)*ways(q,3,N-2*M) for M in range(5*q+1))
    print("q =",q,"COMPLETE" if complete else "PARTIAL",
          "ordered profiles in family",n,"vectors per profile",q**4,
          "certified parameter tuples" if complete else "first unresolved (not a counterexample)",
          n*q**4 if complete else witness_gap,dict(totals),flush=True)
    threshold.cache_clear()

for q,seconds in [(9,15),(27,40),(81,65),(243,95)]:
    sweep(q,seconds)
```
