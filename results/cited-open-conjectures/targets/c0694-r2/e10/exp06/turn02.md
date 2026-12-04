```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import factorial
import numpy as np

def mul(x,y):
    z=0
    while y:
        if y&1: z^=x
        x=(x<<1)^(11 if x&4 else 0)
        y>>=1
    return z

def power(x,n):
    r=1
    for _ in range(n): r=mul(r,x)
    return r

def mob(a,b,c,d,e):
    p=[]
    for x in range(9):
        n,h=(a,c) if x==8 else (mul(a,power(x,e))^b,mul(c,power(x,e))^d)
        p.append(mul(n,power(h,6)) if h else 8)
    return tuple(p)

L=sorted({mob(a,b,c,d,e) for a,b,c,d in __import__('itertools').product(range(8),repeat=4)
          if mul(a,d)!=mul(b,c) for e in (1,2,4)})
B=sorted({tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^v for x in range(8))
          for a,b,c in permutations(range(1,8),3) if a^b!=c for v in range(8)})
W=2*len(B)**2
assert (len(L),len(B),W)==(1512,1344,3612672)
# A right W-coset records the pullback of two interchangeable affine 8-spaces.
rep=[]; lab={}
for p in permutations(range(8)):
    if p not in lab:
        j=len(rep); rep.append(p)
        for q in B: lab[tuple(p[i] for i in q)]=j
assert len(rep)==30 and len(lab)==40320

@lru_cache(None)
def act(p):
    return np.array([lab[tuple(p[i] for i in q)] for q in rep],dtype=np.int32)

def mask(xs): return sum(1<<int(i) for i in xs)
@lru_cache(None)
def pts(m): return tuple(i for i in range(16) if m>>i&1)
def inv(p): return tuple(p.index(i) for i in range(len(p)))

def suborbits(G,n,ks):
    tr={}; st={}; sz={}
    for k in ks:
        for v in combinations(range(n),k):
            m=mask(v)
            if m in tr: continue
            stab=[]; ct=0
            for p in G:
                b=mask(p[i] for i in v)
                if b==m: stab.append(p)
                if b not in tr: tr[b]=(m,inv(p)); ct+=1
            st[m]=stab; sz[m]=ct
            assert ct*len(stab)==len(G)
    return tr,st,sz

U,SU,ZU=suborbits(L,9,(5,6,7,8))
s9=tuple(range(9)); s7=tuple(range(7))
def extend(p,q): return p+tuple(9+i for i in q)
@lru_cache(None)
def sig(p,A):
    a=pts(A); b=pts(65535^A)
    aa=tuple(p[i] for i in a); bb=tuple(p[i] for i in b)
    r={x:i for i,x in enumerate(sorted(aa))}; s={x:i for i,x in enumerate(sorted(bb))}
    return act(tuple(r[x] for x in aa)),act(tuple(s[x] for x in bb))

swap=[]
for i,j in combinations(range(16),2):
    t=list(range(16)); t[i],t[j]=t[j],t[i]; swap.append(tuple(t))

def pad(k):
    return [p+tuple(range(k,7)) for p in permutations(range(k))]
def parity(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2

def pcheck(M,y,p,e=8):
    # Eliminate unit pivots over Z/p^e, then divide the remaining system by p.
    mod=p**e
    A=np.column_stack((M,y)).astype(np.int64)%mod
    r=0; stage=0; stages=[]
    while mod>1:
        start=r
        for c in range(r,M.shape[1]):
            nz=np.flatnonzero(A[r:,c]%p)
            if not len(nz): continue
            i=r+int(nz[0])
            A[[r,i]]=A[[i,r]]
            A[:,[r,c]]=A[:,[c,r]]
            A[r,r:]=A[r,r:]*pow(int(A[r,r]),-1,mod)%mod
            ids=np.flatnonzero(A[r+1:,r])+r+1
            if len(ids):
                A[ids,r:]=(A[ids,r:]-A[ids,r,None]*A[r,r:])%mod
            r+=1
        stages.append(r-start)
        assert not np.any(A[r:,r:-1]%p)
        if np.any(A[r:,-1]%p): return ('NO',stage+1,stages)
        if r==len(A): break
        A[r:,r:]//=p; mod//=p; stage+=1
    return ('pass',stages)

def test(name,P):
    V,SV,ZV=suborbits(P,7,(0,1,2,3))
    mixed=any(parity(p) for p in P)
    ids={}; data={}; sizes=[]; signs=[]
    for u in SU:
        for v in SV:
            if u.bit_count()+v.bit_count()!=8: continue
            m=u+(v<<9)
            base=np.arange(900,dtype=np.int32).reshape(30,30)
            for gens in ([extend(p,s7) for p in SU[u]],[extend(s9,p) for p in SV[v]]):
                old=base.copy()
                for p in gens:
                    a,b=sig(p,m)
                    np.minimum(base,old[np.ix_(a,b)],out=base)
            roots,back,cnt=np.unique(base,return_inverse=True,return_counts=True)
            k=len(sizes); ids[m]=back.reshape(30,30)+k
            data[m]=(k,roots//30,roots%30)
            sizes.extend(int(c)*ZU[u]*ZV[v] for c in cnt)
            baseperm=pts(m)+pts(65535^m)
            signs.extend(parity(baseperm)^parity(rep[a])^parity(rep[b]) for a,b in zip(roots//30,roots%30))
    n=len(sizes)
    assert sum(sizes)*W==factorial(16)
    M=np.zeros((n,n),dtype=np.int32)
    for m,(k,a,b) in data.items():
        cols=np.arange(k,k+len(a))
        for t in swap:
            tm=mask(t[i] for i in pts(m))
            flip=(tm&511).bit_count()<5
            new=tm^65535 if flip else tm
            u,p=U[new&511]; v,q=V[new>>9]; h=extend(p,q)
            aa,bb=sig(tuple(h[x] for x in t),m)
            ix=ids[u+(v<<9)]
            dest=ix[bb[b],aa[a]] if flip else ix[aa[a],bb[b]]
            M[dest,cols]+=1
    assert np.all(M.sum(axis=0)==120)
    sizes=np.array(sizes,dtype=np.int64)
    assert np.all(M@sizes==120*sizes)
    signs=np.array(signs)
    if not mixed:
        assert not M[np.ix_(signs==0,signs==0)].any()
        M=M[np.ix_(signs==1,signs==0)]
        sizes=sizes[signs==1]
    nums=sizes*W
    den=(2 if mixed else 1)*1512*112
    assert np.all(nums%den==0)
    y=nums//den
    assert sum(y)==61776000
    print(name,'projected odd rows x columns',M.shape,'smallest row mass',min(y),flush=True)
    for p in (2,3,5,7):
        print(' ',p,pcheck(M,y,p),flush=True)
    return M,y

for n in (7,6,5,4,3):
    test('L*S'+str(n),pad(n))
P=[tuple((a*i+b)%7 for i in range(7)) for a in range(1,7) for b in range(7)]
test('L*AGL1(7)',P)
```
