```python
from pathlib import Path
from functools import lru_cache
from collections import Counter
from itertools import combinations
from fractions import Fraction
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start = time.monotonic()
warnings.filterwarnings("ignore", category=OptimizeWarning)
root = Path("/tmp/seven-walsh-chambers-zzcv0m9v")
root.mkdir(exist_ok=True)
if (root/"keys.json").exists():
    rows = [(int(k,16),tuple(ms)) for k,ms in json.loads((root/"keys.json").read_text())]
elif (root/"chambers.jsonl").exists():
    rows = [(int(k,16),tuple(ms)) for k,_,_,ms,_ in map(json.loads,(root/"chambers.jsonl").open())]
else:
    V = np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
    dn = [sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
    up = [sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
    def walk(pool,k=0,ms=()):
        yield k,ms
        while pool:
            b=pool&-pool; s=b.bit_length()-1; pool^=b
            yield from walk(pool&~up[s],k|dn[s],ms+(s,))
    rows = []
    for k,ms in walk((1<<128)-1):
        if not k: continue
        mi=[s for s in range(128) if not k>>s&1 and not (dn[s]^(1<<s))&~k]
        if mi:
            H=(V[mi,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
            if not linprog(np.ones(7),A_ub=-H,b_ub=-np.ones(len(H)),
                           method="highs-ds",options={"threads":1}).success: continue
        rows.append((k,ms))
assert hashlib.sha256(b"".join(k.to_bytes(16,"little") for k,_ in rows)).hexdigest()=="cec9f60d8a13e649e1b03eb7e472f352e2df461fa4360dea06918c7af4421f1f"

# H_j bounds the sum of singleton coefficients on the entire suffix [j,a).
# Restrict all earlier coordinates. Every restricted Boolean table has support
# in the induced suffix ideal: any monomial contributing to T contains T.
# Conversely, any legal suffix table extends by ignoring earlier coordinates.
scale=1<<20
def wal(a):
    return np.array([[1-2*((s&x).bit_count()%2) for s in range(1<<a)]
                     for x in range(1<<a)],dtype=np.int32)
W4=((1-2*((np.arange(65536,dtype=np.int32)[:,None]>>np.arange(16))&1))@wal(4)).astype(np.int8)
S4=(W4!=0)@(1<<np.arange(16,dtype=np.int32))
L4=W4[:,[1,2,4,8]].sum(axis=1,dtype=np.int32)
@lru_cache(None)
def boolean_peak(a,J):
    if a<=4:
        return int(L4[(S4&~J)==0].max())*(scale//16)
    assert a==5
    # f=(g+h)/2 + x_4(g-h)/2. Both slices have support in J0;
    # outside J1 their Walsh transforms must coincide. These conditions
    # are jointly necessary and sufficient. Group, then optimize independently.
    J0=J&65535; J1=J>>16
    keep=(S4&~J0)==0
    cols=[s for s in range(16) if (J0^J1)>>s&1]
    gp=L4[keep]+W4[keep,0]; hm=L4[keep]-W4[keep,0]
    if cols:
        B=np.ascontiguousarray(W4[keep][:,cols]).view(np.dtype((np.void,len(cols)))).ravel()
        _,idx=np.unique(B,return_inverse=True)
        idx=idx.ravel()
        p=np.full(int(idx.max())+1,-1000,dtype=np.int32)
        m=p.copy()
        np.maximum.at(p,idx,gp);np.maximum.at(m,idx,hm)
        z=int((p+m).max())
    else:
        z=int(gp.max()+hm.max())
    return z*(scale//32)

ZZ={a:wal(a)[:1<<(a-1)].astype(np.int64) for a in [6,7]}
odd={a:sum(1<<s for s in range(1<<a) if s.bit_count()%2) for a in [6,7]}
duals={}
@lru_cache(None)
def box_peak(a,forbid):
    # For ANY integer coefficients y and d>0, the L1 residual below is a
    # valid upper bound. Antipodal oddization retains every singleton.
    Z=ZZ[a]; b=Z[:,[1<<i for i in range(a)]].sum(axis=1)
    cols=[s for s in range(1<<a) if forbid>>s&1]
    A=Z[:,cols]
    d=1; y=np.zeros(len(cols),dtype=np.int64)
    if cols:
        lp=linprog(-b,A_eq=A.T,b_eq=np.zeros(len(cols)),bounds=(-1,1),
                   method="highs-ds",options={"threads":1})
        assert lp.success
        fs=[Fraction(float(x)).limit_denominator(512) for x in lp.eqlin.marginals]
        d=math.lcm(*(f.denominator for f in fs))
        if d<=10**7:
            y=np.array([f.numerator*(d//f.denominator) for f in fs],dtype=np.int64)
        else:
            d=scale; y=np.rint(d*lp.eqlin.marginals).astype(np.int64)
    assert sum(abs(int(v)) for v in y)+7*d<10**13
    total=int(np.abs(d*b + A@y).sum())
    den=d*len(b)
    upper=(total*scale+den-1)//den
    duals[a,forbid]=(d,[(s,int(v)) for s,v in zip(cols,y) if v],upper)
    return upper

@lru_cache(None)
def envelope(K,a):
    H=[]
    for j in range(a):
        b=a-j
        J=sum(((K>>(s<<j))&1)<<s for s in range(1<<b))
        h=boolean_peak(b,J) if b<=5 else box_peak(b,odd[b]&~J)
        # Coordinate flips preserve support, so a shorter suffix's maximum
        # cannot exceed the longer suffix's maximum.
        H.append(min(H[-1],h) if H else h)
    return tuple(x-y for x,y in zip(H,H[1:]+[0]))

@lru_cache(None)
def pay(den):
    l=math.lcm(*range(1,7*den+1))
    return l,[0]+[l//i for i in range(1,7*den+1)]

@lru_cache(maxsize=400000)
def works(w,Q,den):
    # Summation by parts gives A dot r <= (w dot r)/scale.
    # Pooling a decreasing ratio transfers numerator to the right, which
    # only increases the dot product. Then use Cauchy on the pooled blocks.
    L,p=pay(den)
    stack=[]; h=0
    for z,q in zip(w,Q):
        h+=z
        if not q: continue
        while stack and stack[-1][0]*q>h*stack[-1][1]:
            b,t=stack.pop(); h+=b; q+=t
        stack.append((h,q)); h=0
    return h==0 and den*sum(b*b*p[t] for b,t in stack)<=scale**2*L

@lru_cache(None)
def qvec(a,terms):
    return tuple(sum(z*((s>>i)&1) for s,z in terms) for i in range(a))
def test(a,w,terms):
    return works(w,qvec(a,terms),sum(z for _,z in terms))

def find(a,w,ms):
    for m in ms:
        T=((m,1),)
        if test(a,w,T):return T
    for z,t in [(1,1),(1,2),(2,1),(1,3),(3,1),(2,3),(3,2)]:
        for m,n in combinations(ms,2):
            T=((m,z),(n,t))
            if test(a,w,T):return T
    for sub in combinations(ms,3):
        T=tuple((s,1) for s in sub)
        if test(a,w,T):return T
    if len(ms)>3:
        T=tuple((s,1) for s in ms)
        if test(a,w,T):return T

cert=[];g=Counter(); envs=set()
for K,ms in rows:
    a=sum(K>>(1<<i)&1 for i in range(7))
    d=max(m.bit_count() for m in ms)
    w=envelope(K,a);envs.add(w)
    T=find(a,w,ms)
    g[a,d,T is not None]+=1
    if T is not None: cert.append((hex(K),w,T))
body=json.dumps(cert,separators=(",",":"))
(root/"suffix-certificates.json").write_text(body)
(root/"suffix-box-duals.json").write_text(json.dumps([(a,hex(k),v) for (a,k),v in duals.items()]))
print("Certified / total by arity and degree (entries for degrees 0..arity):")
for a in range(8):
    print(a,[(g[a,d,True],g[a,d,True]+g[a,d,False]) for d in range(a+1)])
print("certified chambers:",len(cert),"residual:",len(rows)-len(cert))
print("exact suffix Boolean oracles:",boolean_peak.cache_info().currsize,
      "rational box duals:",len(duals),"distinct envelopes:",len(envs))
print("certificate SHA256:",hashlib.sha256(body.encode()).hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
