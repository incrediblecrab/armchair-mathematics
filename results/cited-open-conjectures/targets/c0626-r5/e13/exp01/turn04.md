```python
import itertools as it
import numpy as np
from collections import Counter, defaultdict

P = 3**np.arange(7, dtype=np.int32)
x = np.arange(729, dtype=np.int32)
D = x[:, None] // P[:6] % 3
A = np.zeros((729,729), dtype=np.int16)
for j in range(6):
    A += (((D[:,j,None] + D[None,:,j]) % 3) * P[j]).astype(np.int16)
M = ((-D % 3) @ P[:6]).astype(np.int16)
W = D.sum(1)
W1, W2 = (D==1).sum(1), (D==2).sum(1)

def template(c):
    span = [0]
    supp = np.flatnonzero(c[1:])+1
    while len(span)<len(c):
        def score(z):
            return 20*int((c[A[z,span]]+c[A[M[z],span]]).sum())-sum(
                int(c[t]==c[z] and c[M[t]]==c[M[z]]) for t in supp)
        z = max((z for z in supp if z not in span),key=score)
        span += A[z,span].tolist()+A[M[z],span].tolist()
    return c[span]

def equiv(t,c,supp,im):
    n=len(im)
    if n==len(t): return True
    for z in supp:
        if c[z]!=t[n] or c[M[z]]!=t[2*n] or z in im: continue
        a,b=A[z,im],A[M[z],im]
        if (np.array_equal(t[n:2*n],c[a]) and np.array_equal(t[2*n:3*n],c[b])
            and equiv(t,c,supp,im+a.tolist()+b.tolist())):
            return True
    return False

def hyper_catalog(r):
    # All check columns lie in the affine plane sum(coordinates)=1.
    # This property is hereditary under shortening the systematic kernel.
    v0=np.flatnonzero(W[:3**r]%3==2)
    parents=[()]
    for d in range(1,12-r):
        n=3**(d-1)
        parents2=[]
        buckets=defaultdict(list)
        for rows in parents:
            rhs=np.zeros(n,dtype=np.int16)
            for i,z in enumerate(rows):
                rhs=A[rhs,np.choose(D[:n,i],[0,z,M[z]])]
            v=v0
            for j in range(r):
                same=[l for l in range(j) if all(D[z,j]==D[z,l] for z in rows)]
                if same: v=v[D[v,same[-1]]<=D[v,j]]
            for t in (1,2):
                vw=v if t==1 else M[v]
                w=t+W[:n]+W[A[vw[:,None],rhs]]
                v=v[~np.any((w==14)|(w==15),axis=1)]
            for z in v.tolist():
                b=rows+(z,)
                yz=np.concatenate([rhs,A[z,rhs],A[M[z],rhs]])
                sig=np.bincount(16*(W1[:3*n]+W1[yz])+W2[:3*n]+W2[yz],
                                minlength=256).astype('<u2').tobytes()
                cols=P[:d].tolist()+(P[:d]@D[list(b),:r]).tolist()
                c=np.bincount(cols,minlength=3*n).astype(np.int16)
                supp=(np.flatnonzero(c[1:])+1).tolist()
                if any(c[0]==t[0] and equiv(t,c,supp,[0]) for t in buckets[sig]):
                    continue
                parents2.append(b)
                buckets[sig].append(template(c))
        parents=parents2
        print("hyper rank",r,"dimension",d,"classes",len(parents),flush=True)
    return parents

def quotient_profiles(b):
    e=tuple(P[:b].tolist())
    tail=np.array(list(it.combinations_with_replacement(range(3**b),7-b)),dtype=np.int16)
    q=np.column_stack([np.tile(e,(len(tail),1)),tail])
    s=np.zeros((len(tail),128),dtype=np.int16)
    for i in range(7):
        n=1<<i
        s[:,n:2*n]=A[s[:,:n],q[:,i,None]]
    sz=np.array([i.bit_count() for i in range(128)])
    bysize=np.stack([np.any(s[:,sz==j]==0,axis=1) for j in range(8)],axis=1)
    return bysize

profiles={b:quotient_profiles(b) for b in (2,3)}
for r,expected in [(6,27),(5,2)]:
    rows=hyper_catalog(r)
    assert len(rows)==expected
    a=r-1
    L=3**a
    for id,row in enumerate(rows):
        # Translate the last basis check column to zero, then drop its coordinate.
        # The 11 pair labels now affinely span F_3^a; the quotient has dimension 7-a.
        h=[int(z%L) for z in (*P[:r],*M[list(row)])]
        dp=np.zeros(L,dtype=np.uint32)
        dp[0]=1
        for z in h:
            dp=dp|(dp[A[:L,M[z]]]<<1)|(dp[A[:L,z]]<<2)
        holes=[int(np.count_nonzero((dp&(1<<(15-j)))==0)) for j in range(8)]
        full=np.array(holes)==0
        counts={b:int(np.count_nonzero(~np.any(profiles[b][:,full],axis=1)))
                for b in range(2,8-a)}
        print("AFF",a,"id",id,"extra",h[r:],"holes",holes,
              "quotient survivors",counts,flush=True)
```
