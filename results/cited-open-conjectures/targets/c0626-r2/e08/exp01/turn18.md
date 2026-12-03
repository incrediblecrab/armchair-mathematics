```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

iv=np.array([0,1,3,2,4],dtype=np.int16)
def pr(d):
    return np.array([v for v in product(range(5),repeat=d)
                     if any(v) and next(t for t in v if t)==1],dtype=np.int16)
def rank(A):
    A=(A%5).copy(); k=0
    for j in range(A.shape[1]):
        t=np.flatnonzero(A[k:,j])
        if not len(t):continue
        i=k+t[0];A[[i,k]]=A[[k,i]]
        b=A[k,j:]*iv[A[k,j]]%5
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j:j+1]*b)%5
        k+=1
        if k==len(A):break
    return k

# On the residual slice R intersect F a failed eligible matching normal
# restricts either to zero or to a scalar form for which this slice misses
# a residue. Compute ALL independent quadratic necessities, not just the
# isolated-vertex ones. This includes cuts constant on five simplex sites.
P={d:pr(d) for d in (2,3,4,5,7)}
bits=np.array([1,2,4,8,16],dtype=np.uint8)
for caps in combinations_with_replacement(range(1,5),6):
    if sum(caps)!=18:continue
    S=np.array([v[1:] for v in product(*(range(c+1) for c in caps)) if sum(v)==10],
               dtype=np.int16)
    hist=Counter()
    for cut in [*P[5],np.zeros(5,dtype=np.int16)]:
        proper=cut.any()
        if proper:
            p=np.flatnonzero(cut)[0]
            A=np.delete(S[(S@cut)%5==0],p,axis=1)
        else:A=S
        d=A.shape[1]; forms=P[d]
        vals=np.bitwise_or.reduce(bits[(A@forms.T)%5],axis=0,initial=np.uint8(0))
        bad=forms[vals!=31]
        i,j=np.triu_indices(d)
        nq=len(i)-rank(bad[:,i]*bad[:,j])
        linear=d-rank(bad)
        hist[bool(proper),bool(linear),nq]+=1
    print("simplex",caps,"(proper cut, linear anchor exists, independent necessary quadrics):",
          sorted(hist.items()),flush=True)

# If a rank-six support has matching-normal quadratic deficiency >=4,
# EVERY rank-seven lift must have deficiency >=4: pull a scalar quadric
# back by contraction of a Pluecker bivector with the lift-kernel vector.
# The pullback is injective (extend any scalar normal by a covector taking
# value 1 on that vector). When the kernel lies in a matching span, its
# contraction is zero, so these matchings impose no spurious condition.
parents=[
 (1,4,4,4,4,5,12,22,22,22),(1,1,4,4,5,5,5,5,10,20),
 (1,1,1,1,4,4,5,5,24,24),(1,1,5,5,18,18,18,18,18,18),
 (1,1,5,5,5,5,5,19,19,20),(1,1,4,4,5,5,5,20,20,20),
 (0,0,1,1,4,4,5,5,20,20)]
T=np.array(list(product(range(5),repeat=2)),dtype=np.int16)
w=32**np.arange(10,dtype=np.int64)
gl=np.array([((T@np.array([[a,b],[c,d]])%5)@np.array([5,1]))
             for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5])
badkeys=np.unique(np.concatenate([np.sort(gl[:,g],axis=1)@w for g in parents]))
def matrows(g):
    G=T[list(g)]
    i,j=next((i,j) for i,j in combinations(range(10),2)
             if (int(G[i,0])*int(G[j,1])-int(G[i,1])*int(G[j,0]))%5)
    free=[t for t in range(10) if t not in (i,j)]
    Z=np.zeros((len(P[7]),10,3),dtype=np.int16)
    Z[:,:,:2]=G
    Z[:,free[:-1],2]=P[7]
    Z[:,free[-1],2]=-P[7].sum(axis=1)%5
    return Z
def match(t):
    if not t:yield ()
    else:
        for i in range(1,len(t)):
            for q in match(t[1:i]+t[i+1:]):yield ((t[0],t[i]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)
labels=np.empty((945,10),dtype=int)
for t in range(5):
    for i in range(2):labels[np.arange(945),M[:,t,i]]=t
B=np.eye(5,dtype=np.int16)[labels,:4]-np.eye(5,dtype=np.int16)[labels[:,0,None],:4]
def residual_check(Z):
    # Recover six scalar coordinates for the matching normals in a basis
    # of the full affine span. If useful, test the actual matching union.
    W=np.array(list(product(range(5),repeat=3)),dtype=np.int16)[1:]@Z.T%5
    if (W.sum(axis=1)==5).any():return ('N5 present',)
    I=next(I for I in combinations(range(1,10),3) if rank(Z[list(I)])==3)
    free=[j for j in range(1,10) if j not in I]
    A=Z[M[:,:4]].sum(axis=2).transpose(0,2,1)%5
    q=[]
    for i in range(4):
        C=np.delete(A,i,axis=2)
        q.append((-1)**i*(np.cross(C[:,0],C[:,1])*C[:,2]).sum(axis=1))
    v=(B[:,free,:]*(np.stack(q,axis=1)%5)[:,None,:]).sum(axis=2)%5
    v=np.unique(v[v.any(axis=1)],axis=0)
    i,j=np.triu_indices(6)
    d=21-rank(v[:,i]*v[:,j])
    if d<4:return ('direct deficiency',d)
    Q=pr(6)
    h=int(np.count_nonzero(((Q@v.T)%5!=0).all(axis=1)))
    return ('direct deficiency, projective union holes',d,h)
for g in parents:
    Z=matrows(g); n0=len(Z)
    # This includes every possible third Gale row modulo the parent rows
    # and scaling. Try every other quotient of the 3-dimensional Gale space.
    for cut in P[3]:
        if not len(Z):break
        p=int(np.flatnonzero(cut)[0]); free=[j for j in range(3) if j!=p]
        rows=(Z[:,:,free]-Z[:,:,p,None]*cut[free])%5
        codes=5*rows[:,:,0]+rows[:,:,1]
        keys=np.sort(codes,axis=1)@w
        excluded=((codes==0).sum(axis=1)<=3)&~np.isin(keys,badkeys)
        Z=Z[~excluded]
    h=Counter(residual_check(z) for z in Z)
    print("exceptional parent",g,"projective third rows",n0,
          "no low-deficiency parent found",len(Z),"direct checks",dict(h),flush=True)
```
