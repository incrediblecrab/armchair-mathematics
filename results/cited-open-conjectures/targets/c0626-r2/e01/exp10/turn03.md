```python
from itertools import product
from collections import Counter, defaultdict
import numpy as np

q = 8
V = list(product(range(2),repeat=3))
P = list(product(range(10),repeat=4))
halves = defaultdict(list)
for t in P:
    halves[sum(t),(t[2]+t[3])%q,(t[1]+t[3])%q].append(t)
rows = []
for k in (8,24):
    for (l,a,b),left in list(halves.items()):
        if (k-l)%8:
            continue
        right = halves.get((k-l,-a%8,-b%8),[])
        rows.extend(s+t for s in left for t in right)
R = np.array(rows,dtype=np.int8)
assert np.all((R@np.array(V))%8==0)
E = R[(R%2==0).all(axis=1)]//2
print("projected count vectors (8 or 24 terms), all/even:",len(R),len(E))

# For every capacity prefix store the minimum capacity at the eighth
# vertex needed to dominate a witness. This tests all carry systems.
def threshold(w,base):
    f=np.full((base,)*7,100,dtype=np.int8)
    np.minimum.at(f,tuple(w[:,:7].T),w[:,7])
    for axis in range(7):
        np.minimum.accumulate(f,axis=axis,out=f)
    return f

# Enumerate all labeled length-47 vertex populations with each <=9.
N=[]
for a,b,c in product(range(10),repeat=3):
    suffix=np.array(P,dtype=np.int8)
    last=47-a-b-c-suffix.sum(axis=1)
    ok=(last>=0)&(last<=9)
    if ok.any():
        N.append(np.column_stack((np.tile([a,b,c],(ok.sum(),1)),suffix[ok],last[ok])).astype(np.int8))
N=np.concatenate(N)
def covered(f,n):
    return f[tuple(n[:,:7].T)]<=n[:,7]

# Two mixed vertices: a strictly interior selection at both makes the
# tag sum adjustable to any target if one has affine tag rank 2, or if
# their two rank-1 tag directions are different.
for j in (1,3,7):
    w=R[(R[:,0]>0)&(R[:,j]>0)].copy()
    w[:,[0,j]]+=1
    w=w[(w<=9).all(axis=1)]
    f=threshold(w,10)
    bad=N[(N[:,0]>=2)&(N[:,j]>=2)&~covered(f,N)]
    print("anchor distance / eligible / missed / missed with both >=3:",
          j.bit_count(),np.count_nonzero((N[:,0]>=2)&(N[:,j]>=2)),len(bad),
          np.count_nonzero((bad[:,0]>=3)&(bad[:,j]>=3)))
    print("misses by anchor populations:",sorted(Counter(
        tuple(sorted((int(r[0]),int(r[j])))) for r in bad).items()))
    print("examples:",bad[:3].tolist())

# Even counts at every vertex, strictly interior at vertex zero. If all
# mixed vertices share one rank-1 direction, its interior choice can
# cancel the contributions at all other vertices.
w=2*E[E[:,0]>0].copy()
w[:,0]+=1
f=threshold(w[(w<=9).all(axis=1)],10)
bad=N[(N[:,0]>=2)&~covered(f,N)]
print("no even interior at anchor 0 by population:",sorted(Counter(map(int,bad[:,0])).items()))
print("examples:",bad[:5].tolist())

# One arbitrarily mixed vertex, all others monochromatic. For each
# tag profile find the exact mask of even local zero-tag sizes, then
# keep only inclusion-minimal masks (monotonicity).
H=N//2
for n in range(2,10):
    masks=set()
    for a,b,c in product(range(n+1),repeat=3):
        d=n-a-b-c
        if d<0: continue
        m=(a,b,c,d)
        attainable={sum(x)//2 for x in product(*(range(v+1) for v in m))
                    if sum(x)%2==0 and (x[1]+x[3])%2==(x[2]+x[3])%2==0}
        masks.add(sum(1<<s for s in attainable))
    mins=sorted(s for s in masks if not any(t!=s and t&s==t for t in masks))
    ix=N[:,0]==n
    failed=np.zeros(ix.sum(),dtype=bool)
    for s in mins:
        w=E[((s>>E[:,0])&1)!=0]
        failed|=~covered(threshold(w,5),H[ix])
    print("one mixed: n, minimal masks, missed populations, examples:",
          n,mins,int(failed.sum()),N[ix][failed][:2].tolist())
```
