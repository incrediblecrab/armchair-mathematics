```python
from functools import lru_cache
from itertools import permutations
from math import comb, gcd, isqrt, lcm
import numpy as np
from scipy.sparse import csr_matrix

p = 1009
n = 5
D = comb(n,2)

@lru_cache(None)
def comp(d):
    if d < 0: return ()
    def rec(k,m):
        if k == 1:
            yield (m,)
        else:
            for i in range(m+1):
                for t in rec(k-1,m-i): yield (i,)+t
    return tuple(rec(n,d))

@lru_cache(None)
def art(d):
    return tuple(t for t in comp(d) if all(x<=j for j,x in enumerate(t)))

sg = {t:(-1)**sum(x>y for i,x in enumerate(t) for y in t[i+1:])
      for t in permutations(range(n))}

def inc(t,j,k):
    return t[:j]+(t[j]+k,)+t[j+1:]

@lru_cache(None)
def vcoeff(B,b):
    if max(b)>=n: return ()
    return tuple((i,z) for i,a in enumerate(art(D-B))
                 if (z:=sg.get(tuple(x+y for x,y in zip(a,b)),0)))

def matrix(B,full):
    words={t:i for i,t in enumerate(comp(3))}
    d=len(art(D-B))
    J=[]; V=[]; I=[0]
    for k in range(1,B+1):
        for s in (1,2,3):
            for t in comp(3-s):
                for b in (comp if full else art)(B-k):
                    start=len(J)
                    for j in range(n):
                        off=d*words[inc(t,j,s)]
                        for i,z in vcoeff(B,inc(b,j,k)):
                            J.append(off+i); V.append(z)
                    if len(J)>start: I.append(len(J))
    return csr_matrix((V,J,I),shape=(len(I)-1,len(words)*d),dtype=np.int64)

def pivots(A):
    M=A.toarray()%p
    h,w=M.shape
    ids=np.arange(h); R=[]; C=[]; det=1
    for j in range(w):
        i=len(R); z=np.flatnonzero(M[i:,j])
        if not len(z): continue
        v=i+z[0]
        if v!=i:
            M[[v,i]]=M[[i,v]]
            ids[[v,i]]=ids[[i,v]]
        a=int(M[i,j]); det=det*a%p
        M[i,j:]=M[i,j:]*pow(a,-1,p)%p
        z=i+1+np.flatnonzero(M[i+1:,j])
        if len(z): M[z,j:]=(M[z,j:]-M[z,j,None]*M[i,j:])%p
        R.append(ids[i]); C.append(j)
        if i+1==h: break
    return R,C,det

def inv(W):
    d=len(W)
    M=np.hstack((W%p,np.eye(d,dtype=np.int64)))
    for i in range(d):
        v=i+np.flatnonzero(M[i:,i])[0]
        if i!=v: M[[v,i]]=M[[i,v]]
        M[i,i:]=M[i,i:]*pow(int(M[i,i]),-1,p)%p
        z=np.flatnonzero(M[:,i]); z=z[z!=i]
        M[z,i:]=(M[z,i:]-M[z,i,None]*M[i,i:])%p
    return M[:,d:]

@lru_cache(None)
def reconstruct(x,m):
    bound=isqrt(m//2)
    a,b=m,x
    c,d=0,1
    while b>bound:
        k=a//b
        a,b=b,a-k*b
        c,d=d,c-k*d
    if d<0: b,d=-b,-d
    if not (0<d<=bound and gcd(b,d)==1 and (b-d*x)%m==0):
        return None
    return b,d

for B in (4,5,6):
    A=matrix(B,False); full=matrix(B,True)
    R,C,det=pivots(A)
    W=A[R]; F=sorted(set(range(A.shape[1]))-set(C))
    neginv=-inv(W[:,C].toarray())%p
    H=np.zeros((A.shape[1],len(F)),dtype=np.int64)
    H[F,np.arange(len(F))]=1
    H[C]=neginv@W[:,F].toarray()%p
    m=p
    verified={}; maxden=0; maxcoeff=0
    for digits in range(1,5):
        for j in range(len(F)):
            if j in verified: continue
            vals=[reconstruct(int(x),m) for x in H[:,j]]
            if any(z is None for z in vals): continue
            den=lcm(*(z[1] for z in vals))
            if den>10**9: continue
            Z=np.array([a*(den//b) for a,b in vals],dtype=np.int64)
            assert Z[F[j]]==den and np.count_nonzero(Z[F])==1
            if (full@Z).any(): continue
            verified[j]=digits
            maxden=max(maxden,den)
            maxcoeff=max(maxcoeff,int(abs(Z).max()))
        if len(verified)==len(F): break
        resid=W@H
        assert not (resid%m).any()
        H[C]+=m*(neginv@((resid//m)%p)%p)
        m*=p
    print("B",B,"full mixed system on pure coordinates",full.shape,
          "pivot rank/product",len(C),det,"exact independent integer vectors",
          len(verified),"of",len(F),"by p-adic digits",
          [sum(z==i for z in verified.values()) for i in range(1,digits+1)],
          "largest denominator and cleared coefficient",maxden,maxcoeff,flush=True)
    assert len(verified)==len(F)
```
