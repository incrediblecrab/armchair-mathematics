```python
from itertools import product, permutations, combinations, combinations_with_replacement, islice
from collections import Counter
import numpy as np
from time import monotonic

# Classify ALL ten-site, affine-rank-seven, N5-free full supports by their
# two Gale rows. Fix two independent columns before enumerating the others.
iv=np.array([0,1,3,2,4],dtype=np.int16)
T=np.array(list(product(range(5),repeat=2)),dtype=np.int16)
gl=np.array([((T@np.array([[a,b],[c,d]])%5)@np.array([5,1]))
             for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5])
pw=32**np.arange(10,dtype=np.int64)
todo=set()
it=combinations_with_replacement(range(25),7)
while batch:=list(islice(it,32768)):
    p=np.array(batch,dtype=np.int16)
    last=((-T[p].sum(axis=1)-[1,1])%5)@np.array([5,1])
    ok=last>=p[:,-1]; n=int(ok.sum())
    z=np.column_stack((p[ok],last[ok],np.full(n,1),np.full(n,5)))
    todo.update((np.sort(z,axis=1)@pw).tolist())
allclasses=Counter(); good=Counter(); selected=[]
while todo:
    key=todo.pop()
    g=(key//pw)%32
    z=np.sort(gl[:,g],axis=1)
    ok=(z==1).any(axis=1)&(z==5).any(axis=1)
    todo.difference_update((z[ok]@pw).tolist())
    tips=int((g==0).sum())
    allclasses[tips]+=1
    if ((T[1:]@T[g].T%5).sum(axis=1)==5).any():continue
    good[tips]+=1
    if tips>=3:selected.append((tips,g))
print("Rank-seven full-site Gale orbits by number of private vertices, before N5 filter",
      sorted(allclasses.items()),"after",sorted(good.items()),flush=True)

def ech(A):
    A=(A%5).astype(np.int16,copy=True);p=[];k=0
    for j in range(A.shape[1]):
        t=np.flatnonzero(A[k:,j])
        if not len(t):continue
        i=k+t[0]
        if i!=k:A[[i,k]]=A[[k,i]]
        A[k,j:]=A[k,j:]*iv[A[k,j]]%5
        a=A[k+1:,j:j+1].copy()
        A[k+1:,j:]=(A[k+1:,j:]-a*A[k,j:])%5
        p.append(j);k+=1
        if k==len(A):break
    return A[:k],p

def null(A):
    E,p=ech(A);f=[i for i in range(A.shape[1]) if i not in p]
    K=np.zeros((A.shape[1],len(f)),dtype=np.int16);K[f]=np.eye(len(f),dtype=np.int16)
    for k in reversed(range(len(p))):
        j=p[k];K[j]=-(E[k,j+1:]@K[j+1:])%5
    return K

def match(t):
    if not t:yield ()
    else:
        for i in range(1,len(t)):
            for q in match(t[1:i]+t[i+1:]):yield ((t[0],t[i]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)
ll=np.empty((945,10),dtype=int)
for t in range(5):
    for i in range(2):ll[np.arange(945),M[:,t,i]]=t
B=np.eye(5,dtype=np.int16)[ll,:4]-np.eye(5,dtype=np.int16)[ll[:,0,None],:4]
p4=list(combinations(range(4),2)); p7=list(combinations(range(7),2))
ex=np.stack([B[:,i+1,a]*B[:,j+1,b]-B[:,i+1,b]*B[:,j+1,a]
             for i,j in p7 for a,b in p4],axis=1).reshape(945,21,6)
drop={(p7.index((a,d)),p7.index((b,c))) for a,b,c,d in combinations(range(7),4)}
qi,qj=np.array([v for v in combinations_with_replacement(range(21),2) if v not in drop]).T

# Expand each standard quadratic into the coordinates of two arbitrary
# input covectors x,y. This accounts for Pluecker identities exactly.
sy=list(combinations_with_replacement(range(7),2))
poly=np.zeros((28,28,196),dtype=np.int16)
for k,(u,v) in enumerate(zip(qi,qj)):
    i,j=p7[u];m,n=p7[v]
    for a,b,s in ((i,j,1),(j,i,-1)):
        for c,d,t in ((m,n,1),(n,m,-1)):
            poly[sy.index(tuple(sorted((a,c)))),sy.index(tuple(sorted((b,d)))),k]+=s*t
def essential(K):
    P=poly@K%5
    D=np.zeros((7,7,28,K.shape[1]),dtype=np.int16)
    for k,(i,j) in enumerate(sy):
        D[i,j]+=P[k]; D[j,i]+=P[k]
    return len(ech(D.reshape(7,-1).T)[1])

# A failed matching on a residual simplex must fail all ten complementary
# triangle splits for each of the two remaining profiles. Compute the exact
# dimension of the ten obstruction quadrics and their essential support.
S=np.vstack((np.zeros((1,7),dtype=np.int16),np.eye(7,dtype=np.int16)[:5]))
def tri(t):
    a,b=S[t[1]]-S[t[0]],S[t[2]]-S[t[0]]
    return np.array([a[i]*b[j]-a[j]*b[i] for i,j in p7],dtype=np.int16)
splitpol=[]
for t in combinations(range(6),3):
    if t[0]!=0:continue
    u=tuple(i for i in range(6) if i not in t)
    a,b=tri(t),tri(u)
    # Direct expansion x wedge y, with both orders of nonstandard monomials.
    P=np.zeros((28,28),dtype=np.int16)
    for i in np.flatnonzero(a):
        for j in np.flatnonzero(b):
            v,z=p7[i];h,k=p7[j]
            for l,m,c in ((v,z,1),(z,v,-1)):
                for n,o,d in ((h,k,1),(k,h,-1)):
                    P[sy.index(tuple(sorted((l,n)))),sy.index(tuple(sorted((m,o))))]+=a[i]*b[j]*c*d
    splitpol.append(P.ravel())
need=len(ech(np.array(splitpol))[1])
print("Independent necessary vanishing quadrics for a failed simplex embedding:",need,flush=True)

hist=Counter(); unresolved=Counter(); examples={}; start=monotonic()
for tips,g in sorted(selected,key=lambda p:(-p[0],tuple(p[1]))):
    G=T[g]
    i,j=next((i,j) for i,j in combinations(range(1,10),2)
             if (int(G[i,0])*int(G[j,1])-int(G[i,1])*int(G[j,0]))%5)
    free=[t for t in range(1,10) if t not in (i,j)]
    G=G[[0]+free+[i,j]]
    A=(G[M[:,:4]].sum(axis=2)%5).transpose(0,2,1)
    q=[]
    for a,b in p4:
        c,d=sorted(set(range(4))-{a,b})
        q.append((-1)**(a+b-1)*(A[:,0,c]*A[:,1,d]-A[:,0,d]*A[:,1,c]))
    P=(ex*(np.stack(q,axis=1)%5)[:,None,:]).sum(axis=2)%5
    P=P[P.any(axis=1)]
    U=np.unique(P*iv[P[np.arange(len(P)),np.argmax(P!=0,axis=1)],None]%5,axis=0)
    K=null(U[:,qi]*U[:,qj])
    e=K.shape[1]
    ess=essential(K) if e==need else -1
    hist[tips,e,ess]+=1
    if e>need or (e==need and ess<=5):
        unresolved[tips]+=1
        examples.setdefault((tips,e,ess),tuple(g.tolist()))
print("All >=3-private-tip orbits: (tips, quadratic deficiency, essential dimension if tight) -> count",
      sorted(hist.items()),flush=True)
print("Not excluded by dimension/support alone",sorted(unresolved.items()),
      "examples (sorted Gale columns encoded 5x+y)",examples,
      "quadratic phase seconds",round(monotonic()-start,1),flush=True)
```
