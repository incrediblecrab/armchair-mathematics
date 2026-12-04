```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start=time.monotonic()
warnings.filterwarnings("ignore",category=OptimizeWarning)

# Next disjoint stratum: {4,5} fits, but {4,6} does not (indices 0..6).
V=np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
dn=[sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
up=[sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool;s=b.bit_length()-1;pool^=b
        yield from walk(pool&~up[s],K|dn[s])
def ints(xs):
    fs=[Fraction(float(x)).limit_denominator(10000) for x in xs]
    d=math.lcm(*(x.denominator for x in fs))
    return np.array([int(x*d) for x in fs],dtype=np.int64)
base=dn[48]|dn[64]
rows=[];reject=0
for K in walk(((1<<128)-1)&~up[80]&~base,base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    opt=dict(method="highs-ds",options={"threads":1})
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),**opt)
    if lp.success:
        z=ints(lp.x)
        assert min(z)>=0 and min(H@z)>0
        rows.append((K,ms))
    else:
        dl=linprog(np.zeros(len(H)),A_ub=H.T,b_ub=np.zeros(7),A_eq=[np.ones(len(H))],
                   b_eq=[1],**opt)
        assert dl.success
        z=ints(dl.x)
        assert min(z)>=0 and max(z)>0 and max(z@H)<=0
        reject+=1
print("exact chamber census:",len(rows),"realized;",reject,"infeasible",flush=True)

# Condition on coordinates i<j. In the equal-sign and opposite-sign cases
# the slice objectives have external fields r_j+r_i and r_j-r_i. Each of
# the four slice tables is Boolean on five bits with support in the induced
# ideal J. Optimizing them independently gives a rigorous upper relaxation.
# We compute both directional Chow frontiers exactly by joining two four-bit
# Walsh tables on every equality column. Signed suffix dominance may be used
# throughout these joins, because it is preserved by vector addition.
W=np.array([[1-2*((s&x).bit_count()%2) for s in range(16)] for x in range(16)],dtype=np.int16)
TT=(1-2*((np.arange(65536,dtype=np.int32)[:,None]>>np.arange(16))&1)).astype(np.int16)
Z=TT@W
sup=(Z!=0)@(1<<np.arange(16,dtype=np.int32))
del TT

def front(A):
    if not len(A):return np.empty((0,7),dtype=np.int16)
    assert A.min()>=-64 and A.max()<=64
    sh=8*np.arange(7,dtype=np.int64)
    key=(A.astype(np.int64)+64)@(1<<sh)
    u=np.unique(key)
    B=(((u[:,None]>>sh)&255)-64).astype(np.int16)
    S=np.cumsum(B[:,::-1],axis=1,dtype=np.int16)
    ix=np.lexsort(S.T[::-1])[::-1];good=[]
    while len(ix):
        i=ix[0];good.append(i)
        ix=ix[np.any(S[ix]>S[i],axis=1)]
    return B[good]
def mink(P,Q):
    return front((P[:,None,:]+Q[None,:,:]).reshape(-1,7))

@lru_cache(None)
def slice_front(i,j,J):
    live=[k for k in range(7) if k not in (i,j)]
    J0=J&65535;J1=J>>16
    z=Z[(sup&~J0)==0]
    cols=[s for s in range(16) if (J0^J1)>>s&1]
    if cols:
        B=np.ascontiguousarray(z[:,cols],dtype=np.int8).view(np.dtype((np.void,len(cols)))).ravel()
        ix=np.argsort(B,kind="stable")
        starts=np.r_[0,np.flatnonzero(B[ix][1:]!=B[ix][:-1])+1]
        z=z[ix]
    else:starts=np.array([0])
    sizes=np.diff(np.r_[starts,len(z)])
    branches=[]
    for sig in (1,-1):
        p=np.zeros((len(z),7),dtype=np.int16)
        p[:,i]=sig*z[:,0];p[:,j]=z[:,0]
        p[:,live[:4]]=z[:,[1,2,4,8]];p[:,live[4]]=z[:,0]
        q=p.copy();q[:,live[4]]*=-1
        pieces=[front(p+q)]
        mid=(sizes>1)&(sizes<=48)
        ns=sizes[mid];ls=starts[mid]
        if len(ns):
            for batch in np.array_split(np.arange(len(ns)),max(1,int((ns@ns)//150000)+1)):
                n=ns[batch];l=ls[batch];off=np.cumsum(n*n)-n*n
                a=np.arange(int(n@n))-np.repeat(off,n*n)
                width=np.repeat(n,n*n);beg=np.repeat(l,n*n)
                pieces.append(front(p[beg+a//width]+q[beg+a%width]))
        for k in np.flatnonzero(sizes>48):
            a=starts[k];b=a+sizes[k]
            pieces.append(mink(front(p[a:b]),front(q[a:b])))
        branches.append(front(np.vstack(pieces)))
    # Uniformly averaging the two types gives denominator 64, not 32.
    res=mink(*branches)
    assert res.min()>=0
    return tuple(tuple(map(int,w)) for w in res)

def embed(x,B):return sum(((x>>k)&1)<<i for k,i in enumerate(B))
@lru_cache(None)
def mapping(i,j):
    B=[k for k in range(7) if k not in (i,j)]
    return tuple(embed(s,B) for s in range(32))
@lru_cache(maxsize=600000)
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
    return d*sum(z*z*(L//q) for z,q in st)<=4096*L

@lru_cache(None)
def qvec(t):
    return tuple(sum((s>>i&1)*a for s,a in t) for i in range(7))
@lru_cache(maxsize=50000)
def pay(i,j,J,t):
    Q=qvec(t);d=sum(a for s,a in t)
    return sum(1<<k for k,w in enumerate(slice_front(i,j,J)) if charged(w,Q,d))
def certify(i,j,J,ms):
    vs=slice_front(i,j,J);rem=(1<<len(vs))-1;pf=[]
    def use(t):
        nonlocal rem
        hit=rem&pay(i,j,J,t)
        if hit:pf.append((t,hex(hit)));rem^=hit
        return not rem
    for m in ms:
        if use(((m,1),)):return pf
    for a,b in [(1,1),(1,3),(3,1),(1,2),(2,1),(2,3),(3,2)]:
        for m,n in combinations(ms,2):
            if use(((m,a),(n,b))):return pf
    for ss in combinations(ms,3):
        if use(tuple((s,1) for s in ss)):return pf
    if len(ms)>3 and use(tuple((s,1) for s in ms)):return pf
    return None

cnt=Counter();which=Counter();digest=hashlib.sha256();res=[]
for K,ms in rows:
    d=max(s.bit_count() for s in ms)
    for i,j in [(0,1),(0,2),(1,2),(0,3)]:
        J=sum(((K>>s)&1)<<p for p,s in enumerate(mapping(i,j)))
        pf=certify(i,j,J,ms)
        if pf is not None:
            which[i,j]+=1;cnt[d,True]+=1
            digest.update(json.dumps((hex(K),i,j,hex(J),slice_front(i,j,J),pf),
                                     separators=(",",":")).encode()+b"\n")
            break
    else:
        cnt[d,False]+=1;res.append((hex(K),ms))
print("degree : (fully certified, chambers)",{d:(cnt[d,True],cnt[d,True]+cnt[d,False])
       for d in sorted({s[0] for s in cnt})})
print("successful conditioning pairs:",sorted(which.items()),"different exact slice joins:",slice_front.cache_info().currsize)
print("remaining chambers:",len(res),"examples:",res[:6])
print("exact certificate digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
