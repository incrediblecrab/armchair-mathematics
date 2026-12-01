```python
from itertools import product
from collections import Counter
import numpy as np,time
start=time.time()
# Representatives of restrictions of PG(4,2) under the stabilizer of a hyperplane.
# On H and V\H the actions are respectively linear and affine on F_2^4.
def rank(vs):
    piv={}
    for v in vs:
        while v:
            k=v.bit_length()
            if k not in piv:piv[k]=v;break
            v^=piv[k]
    return len(piv)
def lut(per):
    a=[0]
    for j in per:a+= [w|(1<<j) for w in a]
    return np.array(a,dtype=np.uint16)
# First classify masks on H, using its nonzero points in positions 1,...,15.
I=np.arange(65536,dtype=np.uint16)
def orbit_reps(perms,used):
    reps=[]
    for i in np.flatnonzero(~used):
        if used[i]:continue
        used[i]=1;rep=int(i);todo=[rep]
        while todo:
            u=todo.pop()
            for f in perms:
                v=f[u]
                if not used[v]:used[v]=1;todo.append(int(v))
        reps.append(rep)
    return reps
rot=[(i>>1)|((i&1)<<3) for i in range(16)]
shear=[i^((i>>1)&1) for i in range(16)]
lower=orbit_reps([lut(rot),lut(shear)],(I%2==1))
# Precompute minimum translation of upper half (only translations, to keep
# generation simple), independent of the lower part.
upper=I[np.minimum.reduce([lut([i^u for i in range(16)]) for u in range(16)])==I]
print("H representatives",len(lower),"upper representatives",len(upper),flush=True)
# Upper half can also be classified modulo stabilizer of lower, found by checking
# all 20160 linear maps on the lower representatives.
GL=[]
for basis in product(range(1,16),repeat=4):
    if rank(basis)!=4:continue
    a=[0]
    for v in basis:a += [w^v for w in a]
    GL.append(a)
def halves(images):
    def make(row):
        arr=np.zeros((len(row),256),dtype=np.uint16)
        for k in range(8):
            arr[:,1<<k:2<<k]=arr[:,:1<<k]|(np.uint16(1)<<row[:,k:k+1])
        return arr
    return make(images[:,:8]),make(images[:,8:])
GL=np.array(GL,dtype=np.uint16);l,h=halves(GL)
utrans=np.minimum.reduce([lut([i^u for i in range(16)]) for u in range(16)])
masks=[]
for a in lower:
    ix=np.nonzero((l[:,a&255]|h[:,a>>8])==a)[0]
    ok=upper
    for i in range(0,len(ix),256):
        sel=ix[i:i+256]
        vv=utrans[l[sel[:,None],ok&255]|h[sel[:,None],ok>>8]]
        ok=ok[np.min(vv,axis=0)>=ok]
    masks.extend(a|(int(b)<<16) for b in ok)
print("parabolic orbit representatives",len(masks),flush=True)
# Enumerate subspaces of V, recorded with the zero vector omitted.
space=[[0]]
for n in range(5):
    ns=set()
    for W in space[-1]:
        el=[i for i in range(1,32) if W&(1<<i)]+[0]
        for j in range(1,32):
            if W&(1<<j):continue
            ns.add(W|sum(1<<(j^i) for i in el))
    space.append(sorted(ns))
def counts(A):
    A=np.array(A,dtype=np.uint32);N=len(A)
    present=[np.ones((N,1),dtype=bool)]
    for k in range(1,6):
        # Intersection with W spans W unless it is contained in some hyperplane of W.
        p=np.ones((N,len(space[k])),dtype=bool)
        for j,W in enumerate(space[k]):
            cuts=np.array([W^H for H in space[k-1] if H&W==H],dtype=np.uint32)
            p[:,j]=np.all((A[:,None]&cuts)!=0,axis=1)
        present.append(p)
    # Characteristic-kernel F^-1 times H = signed monomial by Proposition 4.7.
    # Work in gamma basis using flag h-vector of intermediate ranks instead.
    alpha=[np.ones(N,dtype=np.int64)]
    states={0:np.ones((N,1),dtype=np.int32)}
    for mask in range(1,16):
        j=mask.bit_length()
        old=mask^(1<<(j-1));k=old.bit_length()
        inc=np.array([[int(S&T==S) for T in space[j]] for S in space[k]],dtype=np.int32)
        st=(states[old]@inc)*present[j]
        states[mask]=st;alpha.append(st.sum(axis=1))
    beta=np.stack(alpha)
    for k in range(4):
        for s in range(16):
            if s&(1<<k):beta[s]-=beta[s^(1<<k)]
    a,b,c=beta[15],beta[14]+beta[13]+beta[11],beta[10]
    disc=b*b-4*a*c
    elig=present[5][:,0]
    return disc[elig],np.stack([a,b,c])[:,elig],A[elig]
low=2**62;ct=0;bad=0;eg=None
for i in range(0,len(masks),256):
    ds,gs,xx=counts(masks[i:i+256])
    if not len(ds):continue
    j=int(np.argmin(ds))
    if ds[j]<low:low=int(ds[j]);eg=(int(xx[j]),list(map(int,gs[:,j])))
    bad+=int(np.sum(ds<0));ct+=len(ds)
print("rank 5 cases",ct,"negative",bad,"smallest discriminant",low,"example",eg,"elapsed",round(time.time()-start))
```
