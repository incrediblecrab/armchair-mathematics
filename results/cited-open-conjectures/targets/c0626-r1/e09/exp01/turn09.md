```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
import numpy as np

# Every maximal pairing has the exceptional four-site margins in BOTH
# projections. Swapping the singleton with an endpoint changes only one
# pair sum; its source count would become -2 mod p, neither 0 nor -1.
# Hence each of the seven odd binary labels is monochromatic in C15^2.
# For the even label, re-pairing any four terms preserves their unordered
# pair sums in each projection (even for p=3: counts change by at most
# two, and two equal replacement sums are fixed by their total).
# Thus in each projection all but at most one endpoint are identical.
# Pair the two exceptional endpoints together, if distinct. There is a
# maximal pairing with <=7+2=9 joint sites. Test the eight-site case here.
C=((0,0),(0,1),(1,0),(1,1))
def sym(cap,p):
    return [pi for pi in permutations(range(4)) if all(
        (cap[pi[0]][j]+cap[3][0]*(cap[pi[2]][j]-cap[pi[0]][j])+
         cap[3][1]*(cap[pi[1]][j]-cap[pi[0]][j])-cap[pi[3]][j])%p==0
        for j in (0,1))]
def local(edge,axis,p):
    co=[x[axis] for x in edge]
    pivot=[co.index(i) for i in range(4)]
    free=[j for j in range(len(co)) if j not in pivot]
    a=np.zeros((p**len(free),len(co)),dtype=np.int16)
    n=np.arange(len(a))
    a[:,pivot]=-1
    for i,j in enumerate(free):
        a[:,j]=(n//p**i)%p
        a[:,pivot[co[j]]]-=a[:,j]
    return a%p
@cache
def half(k):
    # All weak compositions with sum <=15 into k slots, entries <=14.
    v=np.array(list(combinations(range(15+k),k)),dtype=np.int16)
    a=np.diff(v,axis=1,prepend=np.full((len(v),1),-1,dtype=np.int16))-1
    return a[a.max(axis=1)<=14]
def keys(V,xy,opposite):
    s=V@xy
    if opposite: s=-s
    n=V.sum(axis=1)
    if opposite: n=15-n
    return ((((n*3+s[:,0]%3)*3+s[:,1]%3)*5+s[:,2]%5)*5+s[:,3]%5)
def zero15(xy):
    h=len(xy)//2
    a,b=half(h),half(len(xy)-h)
    i,j=keys(a,xy[:h],False),keys(b,xy[h:],True)
    perm=j.argsort(); j=j[perm]
    low=j.searchsorted(i); high=j.searchsorted(i,side='right')
    m=high-low
    left=np.repeat(np.arange(len(a)),m)
    start=np.repeat(low-np.cumsum(m)+m,m)
    right=perm[start+np.arange(len(left))]
    return np.column_stack((a[left],b[right]))
def asbits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def safe15(v,z):
    if not len(v): return []
    bits=[[asbits(v[:,i]>=t) for t in range(15)] for i in range(v.shape[1])]
    live=(1<<len(v))-1
    # Prefer forbidden subvectors that dominate many candidates.
    freq=np.array([[b.bit_count()/len(v) for b in a] for a in bits])
    rank=np.prod(freq[np.arange(v.shape[1]),z],axis=1)
    for idx in np.argsort(-rank):
        if not rank[idx] or not live: break
        q=z[idx]
        hit=live
        for i in np.flatnonzero(q):
            hit &= bits[i][q[i]]
            if not hit: break
        live ^= hit
    out=[]
    while live:
        b=live&-live
        out.append(v[b.bit_length()-1]); live^=b
    return out
def has30(v,xy):
    # 30-zero iff an 11-subvector has the entire 41-pair spatial sum.
    target=tuple((v@xy)%[3,3,5,5])
    layers=[{(0,0,0,0)}]+[set() for _ in range(11)]
    for n,g in zip(v,xy.tolist()):
        for _ in range(int(n)):
            for j in range(11,0,-1):
                layers[j].update(((a+g[0])%3,(b+g[1])%3,(c+g[2])%5,(d+g[3])%5)
                                 for a,b,c,d in layers[j-1])
        if target in layers[11]: return True
    return False

for D in (C,C[:3]+((1,2),)):
    acts=[tuple(4*f[i]+g[j] for i,j in product(range(4),repeat=2))
          for f in sym(C,3) for g in sym(D,5)]
    seen=set(); stats=Counter(); ex=None
    for E in combinations(range(16),8):
        if E in seen: continue
        edge=[divmod(e,4) for e in E]
        if any(len({q[i] for q in edge})<4 for i in (0,1)): continue
        orb={tuple(sorted(f[e] for e in E)) for f in acts}
        seen.update(orb); w=len(orb)
        a,b=local(edge,0,3),local(edge,1,5)
        v=((10*a[:,None,:]+6*b[None,:,:])%15).reshape(-1,len(E))
        v=v[(v.sum(axis=1)==41)&(v.min(axis=1)>0)]
        xy=np.array([C[i]+D[j] for i,j in edge],dtype=np.int16)
        z=zero15(xy)
        assert np.all(z.sum(axis=1)==15) and not ((z@xy)%[3,3,5,5]).any()
        left=safe15(v,z)
        stats['supports']+=w
        stats['margin profiles']+=w*len(v)
        stats['avoid 15']+=w*len(left)
        for q in left:
            if not has30(q,xy):
                stats['avoid 15 and 30']+=w
                if ex is None: ex=tuple(zip(E,map(int,q)))
    print("cap",D,"eight joint sites",dict(stats),"first survivor",ex,flush=True)
```
