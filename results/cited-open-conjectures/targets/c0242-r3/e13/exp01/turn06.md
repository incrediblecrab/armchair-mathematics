```python
from math import comb, isqrt
import numpy as np

n, m = 8281, 8278
def primes(lo, hi):
    return [p for p in range(lo, hi+1)
            if p >= 2 and all(p%d for d in range(2, isqrt(p)+1))]
def band(p):
    a,r = divmod(m,p)
    assert a < p and r+3 < p
    return {k for j in range(a+1) for k in range(j*p,j*p+r+4)}
def runs(xs):
    ans = []
    for k in sorted(xs):
        if ans and k == ans[-1][1]+1:
            ans[-1] = (ans[-1][0],k)
        else:
            ans.append((k,k))
    return ans

known = set(range(523)) | set(range(3889,4393)) | set(range(7759,n+1))
states = [frozenset(),frozenset([
    493,495,498,499,500,501,502,503,506,507,508,510,513,514,515,516,517,519,520,
    3889,3890,3891,3892,3893,3894,3895,3896,3901,3905,3906,4375,4376,4380,
    4385,4386,4387,4388,4389,4390,4391,4392,7761,7762,7764,7765,7766,7767,
    7768,7771,7773,7774,7775,7778,7779,7780,7781,7782,7783,7786,7788])]
assert all(st <= known for st in states)
rep = 0x0001000100010001
def pack(v):
    return sum(int(z) << (16*i) for i,z in enumerate(v))
def add(x,y,p):
    z=x+y
    flags=((z+np.uint64((32768-p)*rep)) & np.uint64(32768*rep)) >> np.uint64(15)
    return z-flags*np.uint64(p)
def subs(keys,p):
    a=np.empty(1<<len(keys),dtype=np.uint64)
    a[0]=0
    for i,c in enumerate(keys):
        d=1<<i
        a[d:2*d]=add(a[:d],np.uint64(c),p)
    return a
def buckets(A,B,p):
    ac=(A & np.uint64(65535)).astype(np.int32)
    bc=(B & np.uint64(65535)).astype(np.int32)
    ix=np.argsort(bc,kind="stable").astype(np.int32)
    starts=np.searchsorted(bc[ix],np.arange(p+1)).astype(np.int32)
    ar=np.arange(len(A),dtype=np.int32)
    B=B[ix]
    def get(e):
        v=(e-ac)%p
        begin=starts[v]
        counts=starts[v+1]-begin
        ends=counts.cumsum(dtype=np.int32)
        ai=np.repeat(ar,counts)
        bi=np.arange(len(ai),dtype=np.int32)+(begin+counts-ends)[ai]
        return add(A[ai],B[bi],p),ai.astype(np.int64)+len(A)*ix[bi].astype(np.int64)
    return get
def matches(lk,rk):
    if not len(lk) or not len(rk):
        return
    lp=np.argsort(lk,kind="stable")
    sl=lk[lp]
    rp=np.argsort(rk,kind="stable")
    sr=rk[rp]
    pos=np.searchsorted(sl,sr)
    for i in np.flatnonzero(sl[np.minimum(pos,len(sl)-1)]==sr):
        j=int(pos[i])
        while j<len(sl) and sl[j]==sr[i]:
            yield int(lp[j]),int(rp[i])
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
    ids=sorted(B-known)
    cols={k:tuple(coeff(k-t) for t in range(4))
          for k in set(ids).union(*(st & B for st in states))}
    g=(len(states)-1).bit_length()
    nl=min(len(ids),(len(ids)+g)//2)
    nr=len(ids)-nl
    pos=[pack(cols[k]) for k in ids[:nl]]
    neg=[pack(tuple(-v%p for v in cols[k])) for k in ids[nl:]]
    off=np.array([pack(tuple(-sum(cols[k][t] for k in st & B)%p for t in range(4)))
                  for st in states],dtype=np.uint64)
    out=[]
    def record(labL,labR):
        stid,rm=divmod(int(labR),1<<nr)
        mask=int(labL)|(rm<<nl)
        st=states[stid] | frozenset(k for i,k in enumerate(ids) if mask>>i & 1)
        assert all(sum(cols[k][t] for k in st & B)%p==0 for t in range(4))
        out.append(st)
    if len(ids)+g<=40:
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
    print(p,"new",len(ids),"input",len(states),"matched",len(out),flush=True)
    states,known=out,known|B

pool={p:band(p) for p in primes(3307,3888)+primes(6615,7758)}
needed=set(range(3310,n-3310+1))
while not (needed <= known and all(not (st & needed) for st in states)):
    p=min(pool,key=lambda s:(len(pool[s]-known),-s))
    cost=len(pool[p]-known)
    if cost+(len(states)-1).bit_length()>49:
        print("next costs:",sorted((len(B-known),s) for s,B in pool.items())[:12],flush=True)
        print("next new intervals:",p,runs(pool[p]-known),flush=True)
        break
    join(p,pool.pop(p))

print("assigned:",runs(known),"labels:",len(states),
      "possible occupied folded on assigned bits:",runs({min(k,n-k) for st in states for k in st}))
print("remaining target intervals (folded):",
      runs(k for k in range(3310,4141)
           if k not in known or n-k not in known or any(k in st or n-k in st for st in states)))
if len(states)<=12:
    print("labeled supports on assigned bits:",[sorted(st) for st in states])
```
