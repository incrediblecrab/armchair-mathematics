```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

# Joint CRT test on the SAME 41 intact pairs. The exchange computation in
# turn 7 forces four sites in each projection with counts -1 modulo p.
# No joint site can have 15 pairs. Consequently its two residues specify
# its positive multiplicity uniquely, without enumerating compositions.
def sym(cap,p):
    return [pi for pi in permutations(range(4)) if all(
        (cap[pi[0]][j]+cap[3][0]*(cap[pi[2]][j]-cap[pi[0]][j])+
         cap[3][1]*(cap[pi[1]][j]-cap[pi[0]][j])-cap[pi[3]][j])%p==0
        for j in (0,1))]
def relation(cap,p):
    x,y=cap[-1]
    d=((x+y-1)%p,-y%p,-x%p,1)
    assert sum(d)%p==0 and all(sum(v*q[j] for v,q in zip(d,cap))%p==0 for j in (0,1))
    return np.array(d,dtype=np.int16)
def local(edge,axis,p):
    coord=[q[axis] for q in edge]
    pivot=[coord.index(i) for i in range(4)]
    free=[j for j in range(len(edge)) if j not in pivot]
    a=np.zeros((p**len(free),len(edge)),dtype=np.int16)
    n=np.arange(len(a))
    for k,j in enumerate(free):
        a[:,j]=(n//p**k)%p
        a[:,pivot[coord[j]]]-=a[:,j]
    return a,pivot
def lift(a,ii,target,p):
    b=a.copy()
    b[:,ii]+=target
    return b%p
def crt(a,b):
    return ((10*a[:,None,:]+6*b[None,:,:])%15).reshape(-1,a.shape[1])
C=((0,0),(0,1),(1,0),(1,1))
for D in (C, C[:3]+((1,2),)):
    acts=[tuple(4*f[i]+g[j] for i,j in product(range(4),repeat=2))
          for f in sym(C,3) for g in sym(D,5)]
    d=relation(C,3); e=relation(D,5)
    print("mod-5 cap",D,"joint symmetry order",len(acts),flush=True)
    for k in (4,5,6,7):
        seen=set(); counts=Counter(); ex=None
        for E in combinations(range(16),k):
            if E in seen: continue
            edge=tuple(divmod(x,4) for x in E)
            if any(len({q[i] for q in edge})<4 for i in (0,1)): continue
            orb={tuple(sorted(f[x] for x in E)) for f in acts}
            seen.update(orb); w=len(orb)
            a,ii=local(edge,0,3); b,jj=local(edge,1,5)
            v=crt(lift(a,ii,-1,3),lift(b,jj,-1,5))
            v=v[(v.sum(axis=1)==41)&(v.min(axis=1)>0)]
            counts["margin profiles"]+=w*len(v)
            if not len(v): continue
            zero=[]
            for l,m in product(range(3),range(5)):
                z=crt(lift(a,ii,l*d,3),lift(b,jj,m*e,5))
                zero.append(z[np.isin(z.sum(axis=1),(15,30))])
            z=np.concatenate(zero)
            assert all((sum(z0)%15)==0 for z0 in z)
            for x in v:
                if not (z<=x).all(axis=1).any():
                    counts["no 15/30 intact-pair zero"]+=w
                    if ex is None: ex=tuple(zip(E,map(int,x)))
        print("edges",k,dict(counts),"first surviving (4*row+col,count)",ex,flush=True)
```
