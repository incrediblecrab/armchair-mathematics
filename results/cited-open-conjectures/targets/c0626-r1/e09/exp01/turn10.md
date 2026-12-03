```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
import numpy as np

# Nine joint sites is the last support size: seven monochromatic odd
# labels, plus at most two sites after pairing the even label's exceptions.
C=((0,0),(0,1),(1,0),(1,1))
def sym(cap,p):
    x,y=cap[3]
    return [f for f in permutations(range(4)) if all(
        (cap[f[0]][i]+x*(cap[f[2]][i]-cap[f[0]][i])+
         y*(cap[f[1]][i]-cap[f[0]][i])-cap[f[3]][i])%p==0 for i in (0,1))]

@cache
def residues(coords,p):
    piv=[coords.index(i) for i in range(4)]
    free=[j for j in range(len(coords)) if j not in piv]
    n=np.arange(p**len(free))
    a=np.zeros((len(n),len(coords)),dtype=np.int16)
    a[:,piv]=-1
    for i,j in enumerate(free):
        a[:,j]=(n//p**i)%p
        a[:,piv[coords[j]]]-=a[:,j]
    return (a%p).astype(np.int8)

crt=np.array([[(10*i+6*j)%15 for j in range(5)] for i in range(3)],dtype=np.int16)
# A zero CRT residue cannot represent a positive multiplicity <=14.
cost=crt.copy(); cost[0,0]=100
def candidates(edge):
    a=residues(tuple(i for i,j in edge),3)
    b=residues(tuple(j for i,j in edge),5)
    total=np.zeros((len(a),len(b)),dtype=np.int16)
    for x,y in zip(a.T,b.T):
        total+=cost[x[:,None],y[None,:]]
    u,v=np.where(total==41)
    return crt[a[u],b[v]]

@cache
def half(k):
    t=np.array(list(combinations(range(15+k),k)),dtype=np.int16)
    a=np.diff(t,axis=1,prepend=np.full((len(t),1),-1,dtype=np.int16))-1
    return a[a.max(axis=1)<=14]
def key(a,xy,right):
    s=a@xy
    n=a.sum(axis=1)
    if right: n,s=15-n,-s
    return ((((n*3+s[:,0]%3)*3+s[:,1]%3)*5+s[:,2]%5)*5+s[:,3]%5)
def zero15(xy):
    h=len(xy)//2
    a,b=half(h),half(len(xy)-h)
    i,j=key(a,xy[:h],False),key(b,xy[h:],True)
    perm=j.argsort(); j=j[perm]
    low=j.searchsorted(i); high=j.searchsorted(i,side="right")
    m=high-low
    left=np.repeat(np.arange(len(a)),m)
    right=perm[np.repeat(low-np.cumsum(m)+m,m)+np.arange(len(left))]
    return np.column_stack((a[left],b[right]))

def safe(v,z):
    if not len(v): return []
    def bitmap(t):
        return int.from_bytes(np.packbits(t,bitorder="little").tobytes(),"little")
    ms=[[bitmap(col>=k) for k in range(15)] for col in v.T]
    live=(1<<len(v))-1
    # The floating score only orders the exact integer mask intersections.
    freq=np.array([[m.bit_count()/len(v) for m in r] for r in ms])
    score=freq[np.arange(v.shape[1]),z].prod(axis=1)
    for idx in np.argsort(-score):
        if not live: break
        hit=live
        for i,k in enumerate(z[idx]):
            if k>1:
                hit &= ms[i][k]
                if not hit: break
        live ^= hit
    out=[]
    while live:
        bit=live&-live
        out.append(v[bit.bit_length()-1]); live^=bit
    return out

for D in (C,C[:3]+((1,2),)):
    acts=[tuple(4*f[i]+g[j] for i,j in product(range(4),repeat=2))
          for f in sym(C,3) for g in sym(D,5)]
    seen=set(); stats=Counter(); ex=None
    for E in combinations(range(16),9):
        if E in seen: continue
        edge=[divmod(e,4) for e in E]
        if any(len({q[i] for q in edge})<4 for i in (0,1)): continue
        orb={tuple(sorted(f[e] for e in E)) for f in acts}
        seen.update(orb); w=len(orb)
        v=candidates(edge)
        xy=np.array([C[i]+D[j] for i,j in edge],dtype=np.int16)
        z=zero15(xy)
        assert np.all(z.sum(axis=1)==15) and not ((z@xy)%[3,3,5,5]).any()
        left=safe(v,z)
        stats['support orbits']+=1
        stats['supports']+=w
        stats['margin profiles']+=w*len(v)
        stats['avoid 15']+=w*len(left)
        if left and ex is None: ex=tuple(zip(E,map(int,left[0])))
    print("mod-5 cap",D,"nine joint sites",dict(stats),"first survivor",ex,flush=True)
```
