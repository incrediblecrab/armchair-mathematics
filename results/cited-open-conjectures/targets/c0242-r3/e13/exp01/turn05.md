```python
from math import comb, isqrt
import numpy as np

n, m = 8281, 8278
def primes(a,b):
    return [s for s in range(a,b+1) if all(s%d for d in range(2,isqrt(s)+1))]
def band(p):
    a,r = divmod(m,p)
    assert a < p and r+3 < p
    return {k for j in range(a+1) for k in range(j*p,j*p+r+4)}
def runs(xs):
    ans = []
    for k in sorted(xs):
        if ans and k==ans[-1][1]+1:
            ans[-1]=(ans[-1][0],k)
        else:
            ans.append((k,k))
    return ans

known = set(range(319)) | set(range(3989,4293)) | set(range(7963,8282))
states = [frozenset()]
rep = 0x0001000100010001
def pack(v):
    return sum(int(z) << (16*i) for i,z in enumerate(v))
def add(x,y,p):
    z=x+y
    flags=((z+np.uint64((32768-p)*rep)) & np.uint64(32768*rep)) >> np.uint64(15)
    return z-flags*np.uint64(p)
def subs(keys,p):
    v=np.empty(1<<len(keys),np.uint64)
    v[0]=0
    for i,c in enumerate(keys):
        d=1<<i
        v[d:2*d]=add(v[:d],np.uint64(c),p)
    return v

def buckets(A,B,p):
    a0=(A & np.uint64(65535)).astype(np.int32)
    b0=(B & np.uint64(65535)).astype(np.int32)
    ix=np.argsort(b0,kind="stable").astype(np.int32)
    starts=np.searchsorted(b0[ix],np.arange(p+1)).astype(np.int32)
    ar=np.arange(len(A),dtype=np.int32)
    B=B[ix]
    def get(e):
        v=(e-a0)%p
        begin=starts[v]
        counts=starts[v+1]-begin
        ends=counts.cumsum(dtype=np.int32)
        ai=np.repeat(ar,counts)
        bi=np.arange(len(ai),dtype=np.int32)+(begin+counts-ends)[ai]
        return add(A[ai],B[bi],p), ai.astype(np.int64)+len(A)*ix[bi].astype(np.int64)
    return get

def matches(lk,rk):
    if not len(lk) or not len(rk):
        return
    lp=np.argsort(lk)
    sl=lk[lp]
    rp=np.argsort(rk)
    sr=rk[rp]
    pos=np.searchsorted(sl,sr)
    for h in np.flatnonzero(sl[np.minimum(pos,len(sl)-1)]==sr):
        j=int(pos[h])
        while j<len(sl) and sl[j]==sr[h]:
            yield int(lp[j]),int(rp[h])
            j+=1

def join(p,B):
    global known,states
    a,r=divmod(m,p)
    low=[1]
    for i in range(1,r+1):
        low.append(-low[-1]*(r+1-i)*pow(i,-1,p)%p)
    high=[(-1)**j*comb(a,j)%p for j in range(a+1)]
    def coeff(i):
        j,v=divmod(i,p)
        return high[j]*low[v]%p if 0<=j<=a and v<=r else 0
    cols={k:tuple(coeff(k-t) for t in range(4)) for k in B}
    ids=sorted(B-known)
    g=(len(states)-1).bit_length()
    nl=min(len(ids),(len(ids)+g)//2)
    nr=len(ids)-nl
    pos=[pack(cols[k]) for k in ids[:nl]]
    neg=[pack(tuple(-v%p for v in cols[k])) for k in ids[nl:]]
    off=np.array([pack(tuple(-sum(cols[k][t] for k in st if k in B)%p
                             for t in range(4))) for st in states],dtype=np.uint64)
    out=[]
    def record(labL,labR):
        stid,rm=divmod(int(labR),1<<nr)
        mask=int(labL) | (rm<<nl)
        st=states[stid] | frozenset(k for i,k in enumerate(ids) if (mask>>i)&1)
        assert all(sum(cols[k][t] for k in st if k in B)%p==0 for t in range(4))
        out.append(st)
    if len(ids)+g<=39:
        L=subs(pos,p)
        R=add(off[:,None],subs(neg,p)[None,:],p).ravel()
        for i,j in matches(L,R):
            record(i,j)
    else:
        u=nl//2
        v=min(nr,(nr+g)//2)
        left=buckets(subs(pos[:u],p),subs(pos[u:],p),p)
        right=buckets(subs(neg[:v],p),add(off[:,None],subs(neg[v:],p)[None,:],p).ravel(),p)
        lc=rc=0
        for e in range(p):
            lk,li=left(e)
            rk,ri=right(e)
            lc+=len(lk)
            rc+=len(rk)
            for i,j in matches(lk,rk):
                record(li[i],ri[j])
        assert lc==1<<nl and rc==len(states)*(1<<nr)
    assert frozenset() in out and len(set(out))==len(out)
    print(p,"new",len(ids),"input labels",len(states),"matches",len(out),flush=True)
    states,known=out,known|B

pool={p:band(p) for p in primes(3889,3988)+primes(7760,7962)}
while 3889 in pool:
    p=min(pool,key=lambda s:(len(pool[s]-known),-s))
    join(p,pool.pop(p))
    if p==3889:
        print("3889 occupied folded indices on assigned bits:",
              runs({min(k,n-k) for st in states for k in st}),flush=True)
join(7759,band(7759))
print("assigned:",runs(known),"surviving labels:",[sorted(st) for st in states],flush=True)
```
