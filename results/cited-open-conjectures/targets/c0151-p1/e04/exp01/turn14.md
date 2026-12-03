```python
from itertools import islice, permutations
from collections import Counter
import numpy as np

# Cover all three-level weights continuously, not just selected alphabets:
# w=x*1+y*1_{word>=1}+z*1_{word==2}, for arbitrary x,y,z >= 0.
v=np.arange(15)
A=((4<=(v[:,None]-v)%15)&((v[:,None]-v)%15<=11)).astype(np.int64)
def bracelets():
    a=[0]*16
    def rec(t,p):
        if t==16:
            if 15%p==0:
                x=tuple(a[1:])
                rev=x[::-1]
                if all(x<=rev[k:]+rev[:k] for k in range(15)):
                    yield x
            return
        a[t]=a[t-p]
        yield from rec(t+1,p)
        for z in range(a[t-p]+1,3):
            a[t]=z
            yield from rec(t+1,t)
    yield from rec(1,1)

def cutforms(W):
    Y=np.stack((np.ones_like(W),W>=1,W==2),axis=-1).astype(np.int64)
    G=A@Y
    n=Y.sum(1)
    p=Y.transpose(0,2,1)@G
    incident=Y[:,:,:,None]*G[:,:,None,:]
    e=incident+np.roll(incident,-1,1)+np.roll(incident,-2,1)
    return (4*n[:,:,None]*n[:,None,:]-6*p)[:,None]-3*(e+e.swapaxes(-1,-2))

def copos(M):
    # Boundary minima first. A strict interior minimum missed by the edges
    # requires positive-definite restriction to the affine tangent plane.
    # Its barycentric coordinates are adj(M)1/(1' adj(M)1).
    a,b,c=M[...,0,0],M[...,1,1],M[...,2,2]
    h,g,f=M[...,0,1],M[...,0,2],M[...,1,2]
    ok=(a>=0)&(b>=0)&(c>=0)&((h>=0)|(h*h<=a*b))&((g>=0)|(g*g<=a*c))&((f>=0)|(f*f<=b*c))
    A0,B0,C0=b*c-f*f,a*c-g*g,a*b-h*h
    H,G,F=f*g-c*h,h*f-b*g,h*g-a*f
    neg=(A0+H+G>0)&(B0+H+F>0)&(C0+G+F>0)&(a*A0+h*H+g*G<0)
    return ok&~neg

perms=list(permutations(range(3)))
subs=[np.eye(3,dtype=np.int64)[:,p].cumsum(axis=1) for p in perms]
# In an order cone the columns are the three successive subset indicators.
C=Counter()
patterns=[]
freq=Counter()
it=bracelets()
while batch:=list(islice(it,1024)):
    W=np.array(batch,dtype=np.int64)
    M=cutforms(W)
    C["all bracelets"]+=len(W)
    keep=~copos(M).any(axis=1)
    C["one fixed cut insufficient on unsplit cone"]+=int(keep.sum())
    if not keep.any(): continue
    W,M=W[keep],M[keep]
    fails=np.stack([~copos(H.T@M@H).any(axis=1) for H in subs],axis=1)
    keep=fails.any(axis=1)
    C["unresolved after six order cones"]+=int(keep.sum())
    C["unresolved order cones"]+=int(fails.sum())
    for w,ff in zip(W[keep],fails[keep]):
        key=tuple(np.bincount(w,minlength=3).tolist())
        freq[key]+=1
        if len(patterns)<24:
            patterns.append(("".join(map(str,w)),np.flatnonzero(ff).tolist()))
print(dict(C))
print("Unresolved by counts of the three letters:",freq.most_common(24))
print("First unresolved words and cones (permutations in lex order):",patterns)
```
