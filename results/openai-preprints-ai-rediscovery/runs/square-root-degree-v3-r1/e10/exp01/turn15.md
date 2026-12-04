```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start=time.monotonic()
warnings.filterwarnings("ignore",category=OptimizeWarning)

# Test ALL seven-active, degree-four chambers for a minimal-arity hit.
# In a minimal hit each singleton is nonzero: otherwise zero its weight
# and fix that input to the slice with larger objective. Slice support
# costs cannot increase. Reflect inputs so all seven singletons are positive.
#
# For degree <=4, write w_i=8*fhat(i). These are integers by the Newton
# expansion f=1-2*p on 0/1 inputs, where p has integer coefficients.
# Moreover w mod 2 is in the F2 span of the indicator vectors of the
# allowed four-sets: only degree-four Newton terms survive modulo 2.
#
# Symmetrize on k=6 or 7 bits and take the odd part. Its value at sign
# sum t is P(t)=a*t+b*t^3, |P(t)|<=1, and its singleton sum is E[tP(t)].
# For k=6 this equals 6*P(4)/4. For k=7 it equals
# 7*((6/16)*P(3)/3 + (10/16)*P(5)/5), since E[t^4]/k=3k-2.
# Restriction and averaging thus bound every six-coordinate sum by 12/8
# and the full sum by 14/8. Enumerate the resulting small integer universe.
def compositions(b,k):
    if k==1:
        if b>0:yield (b,)
        return
    for i in range(1,b-k+2):
        for t in compositions(b-i,k-1):yield (i,)+t

ws=[w for b in range(7,15) for w in compositions(b,7) if b-min(w)<=12]
A=np.array(ws,dtype=np.int16)
ALL=(1<<len(ws))-1
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def bits(k):
    while k:
        v=k&-k;yield v.bit_length()-1;k^=v
par=(A%2)@(1<<np.arange(7))
pbits=[pack(par==i) for i in range(128)]
gran={(i,g):pack(A[:,i]%g==0) for i in range(7) for g in (1,2,4,8)}
print("positive integer candidates before chamber constraints:",len(ws),flush=True)

V=np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
dn=[sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
up=[sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool;s=b.bit_length()-1;pool^=b
        yield from walk(pool&~up[s],K|dn[s])
base=dn[15]|dn[64]
rows=[]
for K in walk(((1<<128)-1)&~up[31]&~base,base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),method="highs-ds",options={"threads":1})
    if lp.success:
        z=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
        den=math.lcm(*(t.denominator for t in z))
        v=np.array([int(t*den) for t in z],dtype=np.int64)
        assert min(v)>=0 and min(H@v)>0
        rows.append((K,ms))
assert len(rows)==12364
print("exact positive chamber witnesses:",len(rows),flush=True)

@lru_cache(None)
def lattice(top):
    piv={}
    for s in top:
        while s and s.bit_length() in piv:s^=piv[s.bit_length()]
        if s:piv[s.bit_length()]=s
    span=[0]
    for v in piv.values():span+= [s^v for s in span]
    return sum(pbits[s] for s in span)

# For each four-set B, project to the convex hull of legal four-bit
# Boolean Chow vectors by fixing all other bits. Every nonnegative
# integer normal tested below gives an exact valid inequality.
Z=(1-2*((np.arange(65536,dtype=np.int32)[:,None]>>np.arange(16))&1)).astype(np.int16) @ np.array(
    [[1-2*((s&x).bit_count()%2) for s in range(16)] for x in range(16)],dtype=np.int16)
sup=(Z!=0)@(1<<np.arange(16,dtype=np.int32))
chow=np.abs(Z[:,[1,2,4,8]])
norms=np.array([n for n in product(range(4),repeat=4) if math.gcd(*n)==1],dtype=np.int16)
@lru_cache(None)
def caps(J):
    P=np.unique(chow[(sup&~J)==0],axis=0)
    return (P@norms.T).max(0)
blocks=[]
for B in combinations(range(7),4):
    masks=tuple(sum(((s>>j)&1)<<i for j,i in enumerate(B)) for s in range(16))
    pts,idx=np.unique(A[:,B],axis=0,return_inverse=True)
    blocks.append((masks,2*(pts@norms.T),idx.ravel()))
@lru_cache(None)
def filter4(k,J):
    _,T,idx=blocks[k]
    return pack(np.all(T<=caps(J),axis=1)[idx])

# Certify a candidate by a convex combination of chamber-maximal masks.
# Pooled numerators pay at least as much against nondecreasing r.
@lru_cache(maxsize=400000)
def charged(w,Q,d):
    st=[];b=0
    for v,q in zip(w,Q):
        b+=v
        if not q:continue
        while st and st[-1][0]*q>b*st[-1][1]:
            z,t=st.pop();b+=z;q+=t
        st.append((b,q));b=0
    if b:return False
    L=math.lcm(*(q for _,q in st))
    return d*sum(z*z*(L//q) for z,q in st)<=64*L
@lru_cache(None)
def qvec(t):
    return tuple(sum(a*((s>>i)&1) for s,a in t) for i in range(7))
@lru_cache(None)
def single(s):
    Q=qvec(((s,1),))
    return sum(1<<j for j,w in enumerate(ws) if charged(w,Q,1))
def combos(ms):
    for a,b in [(1,1),(1,3),(3,1),(1,2),(2,1),(2,3),(3,2),(1,4),(4,1)]:
        for m,n in combinations(ms,2):yield ((m,a),(n,b))
    for ss in combinations(ms,3):
        for a,b,c in [(1,1,1),(1,1,2),(1,2,1),(2,1,1)]:
            yield tuple(zip(ss,(a,b,c)))
    if len(ms)>3:yield tuple((s,1) for s in ms)

four=[s for s in range(128) if s.bit_count()==4]
count=Counter();res=[];digest=hashlib.sha256();tot=0;worst=0
for K,ms in rows:
    top=tuple(s for s in four if K>>s&1)
    pool=lattice(top)
    for i in range(7):
        e=max(s.bit_count() for s in bits(K) if s>>i&1)
        pool &=gran[i,1<<(4-e)]
    if not pool:
        count["lattice alone excludes full activity"]+=1
        continue
    for k,(masks,_,_) in enumerate(blocks):
        J=sum(((K>>s)&1)<<j for j,s in enumerate(masks))
        pool &=filter4(k,J)
        if not pool:break
    if not pool:
        count["four-bit hull excludes full activity"]+=1
        continue
    tot+=pool.bit_count();worst=max(worst,pool.bit_count())
    rem=pool;pf=[]
    for s in ms:
        hit=rem&single(s)
        if hit:pf.append((((s,1),),hex(hit)));rem^=hit
    if not rem:count["single masks"]+=1
    else:
        for t in combos(ms):
            d=sum(a for _,a in t);Q=qvec(t)
            hit=sum(1<<j for j in bits(rem) if charged(ws[j],Q,d))
            if hit:pf.append((t,hex(hit)));rem^=hit
            if not rem:break
        count["residual" if rem else "mixtures"]+=1
    if rem:res.append((hex(K),ms,[ws[j] for j in bits(rem)]))
    digest.update(json.dumps((hex(K),hex(pool),pf,hex(rem)),separators=(",",":")).encode()+b"\n")
print("seven-active quartic chambers, minimal-hit test:",dict(count))
print("candidate instances after lattice and four-bit tests:",tot,"max per chamber:",worst)
print("remaining chambers:",len(res),"remaining candidate instances:",sum(len(v) for _,_,v in res))
print("first five residuals (maximal masks, up to three candidate numerators /8):",
      [(k,m,v[:3]) for k,m,v in res[:5]])
print("candidate-and-charge digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
