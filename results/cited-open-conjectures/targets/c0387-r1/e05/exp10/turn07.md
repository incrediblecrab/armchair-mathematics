```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"
from itertools import permutations
from math import comb, sqrt
from sympy import prevprime
import numpy as np

# At each length 13..24, test both pure words and every position of one
# defect in either pure word, including both closure types and ALL indices.
lengths = list(range(13,25))
N = max(lengths)
counts = {n:[] for n in lengths}
primes=[]
p=2**18
for _ in range(32):
    p=int(prevprime(p))
    primes.append(p)

def matrices(k):
    z=2*k
    Q=[(a,b,z-a-b) for a in range(z//3+1) for b in range(a,(z-a)//2+1)]
    idx=np.zeros((z+1,z+1),dtype=np.int32)
    for i,(a,b,c) in enumerate(Q):
        idx[a,c]=i
    K=np.zeros((len(Q),len(Q)),dtype=np.int64)
    X=np.zeros((len(Q),z+1),dtype=np.int64)
    C,M=X.copy(),X.copy()
    for i,(a,b,c) in enumerate(Q):
        u,v,w=np.ogrid[:a+1,:b+1,:c+1]
        x,y,t=u+b-v,v+c-w,w+a-u
        mi=np.minimum(np.minimum(x,y),t)
        ma=np.maximum(np.maximum(x,y),t)
        K[i]=np.bincount(idx[mi,ma].ravel(),minlength=len(Q))
        X[i]=np.bincount((u+v+w).ravel(),minlength=z+1)
        orders=set(permutations((a,b,c)))
        C[i]=len(orders)*X[i]
        for x,y,t in orders:
            M[i,x:x+t+1]+=(x+1)*(y+1)
    assert all(np.array_equal(Y,Y[:,::-1]) for Y in (X,C,M))
    # Keep one representative for h <-> z-h; put its multiplicity at closure.
    h=k+1
    m=np.array([2]*k+[1])
    E=np.concatenate((C[:,:h]*m,M[:,:h]*m),axis=1)
    return K,K.sum(axis=1),X[:,:h],E

def mod(V,p):
    return (V.astype(np.int64)%p).astype(float)

def residues(K,D,X,E,k,p,active):
    q,h=X.shape
    assert q*h*(p-1)**2<2**53
    assert max(max(K.sum(axis=0)),max(D))*(p-1)<2**53
    T=np.ascontiguousarray(K,dtype=float)
    U=np.ascontiguousarray(T.T)
    d=D.astype(float)[:,None]
    answers={n:[] for n in active}
    for mostly_switch in (True,False):
        F=(X%p).astype(float)
        G=(E%p).astype(float)
        E0=np.ascontiguousarray(G.reshape(q,2,h).transpose(1,0,2).reshape(2,-1))
        left=np.empty((N-1,q*h))
        right=np.empty((N-1,2,q*h))
        pure=[]
        for a in range(N):
            pure.append((F.ravel()@E0.T).astype(np.int64)%p)
            if a==N-1:
                break
            right[a]=G.reshape(q,2,h).transpose(1,0,2).reshape(2,-1)
            KF,DF=mod(T@F,p),mod(d*F,p)
            left[a]=(DF if mostly_switch else KF).ravel()
            F=KF if mostly_switch else DF
            G=mod(U@G if mostly_switch else d*G,p)
        # a switches, one repeat, b switches (or the reverse roles).
        H=((left@right.reshape(2*(N-1),-1).T).astype(np.int64)%p).reshape(N-1,N-1,2)
        for n in active:
            answers[n].append(np.vstack([pure[n-1]]+[H[a,n-2-a] for a in range(n-1)]))
    return {n:np.stack(v) for n,v in answers.items()}

for k in range((3*N+2)//2+2):
    K,D,X,E=matrices(k)
    z=2*k
    active=[n for n in lengths if k<=(3*n+2)//2+1]
    vals={n:np.zeros((2,n,2),dtype=object) for n in active}
    # Number of initial compositions times maximum choices at every layer.
    hub=max(comb(j+2,2)*comb(z-j+2,2) for j in range(z+1))
    bound=comb(z+5,5)*hub*int(D.max())**N
    modulus=1
    for p in primes:
        r=residues(K,D,X,E,k,p,active)
        inv=pow(modulus,-1,p)
        for n in active:
            old=vals[n]
            digit=((r[n]-(old%p).astype(np.int64))*inv)%p
            vals[n]=old+modulus*digit.astype(object)
        modulus*=p
        if modulus>bound:
            break
    assert modulus>bound
    for n in active:
        assert vals[n].max()<=bound
        counts[n].append(vals[n])

def roots_certified(g):
    if min(g)<=0:
        return False
    r=np.roots(np.array(g[::-1],dtype=float))
    if any(v.imag!=0 or v.real>=0 for v in r):
        return False
    r=sorted(-v.real for v in r)
    last=0
    for i,(x,y) in enumerate(zip(r,r[1:]),1):
        sep=sqrt(x*y)
        if sep<=last:
            return False
        last=sep
        a,b=sep.as_integer_ratio()
        num,den=g[-1],1
        for c in g[-2::-1]:
            den*=b
            num=c*den-a*num
        if (-1)**i*num<=0:
            return False
    return True

for n,L in counts.items():
    d,s=3*n+4,3*n+2
    h=[sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1)) for i in range(len(L))]
    assert np.array_equal(h[-1],h[s-len(h)+1])
    g=[]
    for i in range(s//2+1):
        g.append(h[i]-sum(comb(s-2*a,i-a)*v for a,v in enumerate(g)))
    gs=list(zip(*(v.ravel().tolist() for v in g)))
    distinct=set(gs)
    print("n, profiles, distinct, nonpositive entries, distinct without negative-simple-root certificate:",
          n,len(gs),len(distinct),sum(v<=0 for G in gs for v in G[1:]),
          sum(not roots_certified(G) for G in distinct))
    print("all-switch crossing closure minimizes every coordinate:",
          all(v[0,0,0]==v.min() for v in g),"its last coefficient:",gs[0][-1],flush=True)
    for i,G in enumerate(gs):
        if min(G)<0:
            key=np.unravel_index(i,(2,n,2))
            print("HIT: length, mostly-repeat flag, defect index (0=pure), mixed closure flag:",
                  n,*key,"L:",[v[key] for v in L],"gamma:",G)
```
