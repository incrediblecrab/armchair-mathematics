```python
# Exhaust all restrictions of PG(4,2), not just random binary examples.
# Use the subgroup preserving the hyperplane x_5=0. Inside it, GL(4,2)
# acts on the hyperplane points; the affine complement also admits translations.
import numpy as np
from math import comb
from scipy.sparse import csr_matrix
from fractions import Fraction

def linearmaps(vs):
    if len(vs)==16:
        yield vs
    else:
        for x in range(1,16):
            if x not in vs:
                yield from linearmaps(vs+[v^x for v in vs])

def byte_lut(perms):
    p=np.asarray(perms,dtype=np.uint32)
    a=np.zeros((len(p),256),dtype=np.uint32);b=a.copy()
    for j in range(8):
        k=1<<j
        a[:,k:2*k]=a[:,:k] | (np.uint32(1)<<p[:,j,None])
        b[:,k:2*k]=b[:,:k] | (np.uint32(1)<<p[:,j+8,None])
    return a,b

L,R=byte_lut(list(linearmaps([0])))
assert len(L)==20160
a,b=byte_lut([[i^x for i in range(16)] for x in range(16)])
m=np.arange(65536,dtype=np.uint32)
bc=(a[:,m&255]|b[:,m>>8]).min(axis=0)
bb,bs=np.unique(bc,return_counts=True)
bs=dict(zip(map(int,bb),map(int,bs)))
seen=set();masks=[];weights=[]
for h in range(0,65536,2):
    if h in seen:continue
    orbit=L[:,h&255]|R[:,h>>8]
    oh=set(map(int,orbit));seen.update(oh)
    K=np.flatnonzero(orbit==h)
    vis=set()
    for v in bb:
        v=int(v)
        if v in vis:continue
        ov=set(map(int,bc[L[K,v&255]|R[K,v>>8]]))
        vis.update(ov)
        masks.append(h|(v<<16));weights.append(len(oh)*len(ov)*bs[v])
assert sum(weights)==2**31
print("parabolic orbits",len(masks),flush=True)

# Generate ambient subspaces; keep U iff its selected points are not all
# contained in any one hyperplane of U. Such U biject with restriction flats.
sp=[[(0,)]]
for j in range(5):
    sp.append(sorted({tuple(sorted(v+tuple(y^x for y in v))) for v in sp[-1]
                      for x in range(1,32) if x not in v}))
amb=[np.array([sum(1<<x for x in v if x) for v in layer],dtype=np.uint32) for layer in sp]
inc={};gap={}
for j in range(1,6):
    for i in range(j):
        z=(amb[j][:,None]&amb[i])==amb[i]
        inc[j,i]=csr_matrix(z.astype(np.int64))
        if i==j-1:
            gap[j]=(amb[j][:,None]^amb[i])[z].reshape(len(amb[j]),-1)
def B(d):return [(-1)**k*comb(d-k,k) for k in range(d//2+1)]

spanning=0;bad=0;low=None;closest=None
for start in range(0,len(masks),128):
    s=np.array(masks[start:start+128],dtype=np.uint32)
    f=[[np.ones((1,len(s)),dtype=np.int64)]]
    for j in range(1,6):
        live=np.ones((len(amb[j]),len(s)),dtype=bool)
        for k in range(gap[j].shape[1]):live&=(gap[j][:,k,None]&s)!=0
        # Apply Prop. 4.6 in the gamma basis below the top, then 4.7
        # at the top. B(d) encodes 1+x+...+x^d in that basis.
        coeff=[np.zeros(live.shape,dtype=np.int64) for k in range((j-(j==5))//2+1)]
        for i in range(j):
            d=j-i
            for k,old in enumerate(f[i]):
                v=inc[j,i]@old
                for l,c in enumerate(B(d-(j==5))):
                    coeff[k+l]+=(-1)**(d-1)*c*v
        f.append([v*live for v in coeff])
    for off in np.flatnonzero(live[0]):
        g0,g1,g2=[int(x[0,off]) for x in f[5]]
        assert min(g0,g1,g2)>0
        W=weights[start+off];spanning+=W
        D=g1*g1-4*g0*g2
        if D<0:
            print("FOUND binary column bitmask",masks[start+off],"gamma",g0,g1,g2,"D",D)
            raise SystemExit
        ratio=Fraction(g1*g1,g0*g2)
        if low is None or ratio<low:low=ratio;closest=(masks[start+off],g0,g1,g2,D)
assert spanning==sum((-1)**(5-i)*2**comb(5-i,2)*len(amb[i])*2**(2**i-1) for i in range(6))
print("labeled spanning restrictions:",spanning,"min g1^2/(g0*g2):",low,"attained:",closest)
```
