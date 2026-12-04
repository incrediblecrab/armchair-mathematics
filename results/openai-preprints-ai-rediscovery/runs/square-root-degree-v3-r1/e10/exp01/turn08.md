```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start=time.monotonic()
warnings.filterwarnings("ignore",category=OptimizeWarning)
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
    d=math.lcm(*(f.denominator for f in fs))
    return np.array([f.numerator*(d//f.denominator) for f in fs],dtype=np.int64)
base=dn[24]|dn[64]
rows=[]
for K in walk(((1<<128)-1)&~up[40]&~base,base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    opt={"method":"highs-ds","options":{"threads":1}}
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),**opt)
    if lp.success:
        z=ints(lp.x)
        assert min(z)>=0 and min(H@z)>0
        rows.append((K,ms))
assert len(rows)==866

def pareto(points):
    vals=set(points)
    pairs=[]
    for w in vals:
        z=0;v=[]
        for x in reversed(w):z+=x;v.append(z)
        pairs.append((tuple(v),w))
    kept=[]
    for v,w in sorted(pairs,reverse=True):
        if not any(all(x<=y for x,y in zip(v,u)) for u,_ in kept): kept.append((v,w))
    return tuple(w for _,w in kept)

def wal(n):
    return np.array([[1-2*((s&x).bit_count()%2) for s in range(1<<n)]
                     for x in range(1<<n)],dtype=np.int16)
W=wal(3); W4=wal(4)
g=(np.arange(3**8)[:,None]//(3**np.arange(8)))%3-1
Z=g@W
ws=(Z!=0)@(1<<np.arange(8)); ps=(g!=0)@(1<<np.arange(8))
@lru_cache(None)
def peak(J):
    a=np.full(256,-1,dtype=np.int32);ok=(ws&~J)==0
    np.maximum.at(a,ps[ok],np.abs(Z[ok,0]))
    return tuple(map(int,a))
@lru_cache(None)
def heavy(J5,J6):
    a,b=peak(J5),peak(J6);ans=[]
    for D in range(256):
        free=255^D;p=free;pts=[]
        while True:
            if a[p]>=0 and b[free^p]>=0:pts.append((4*a[p],4*b[free^p]))
            if not p:break
            p=(p-1)&free
        if pts:ans.append((D,pareto(pts)))
    return tuple(ans)

@lru_cache(None)
def local(top,xy,d):
    cells=[list(product((-1,1),repeat=4)) if d>>i&1 else [(0,)*4] for i in range(2)]
    pts=[]
    for u,v in product(*cells):
        t=np.array([x for pair in zip(u,v) for x in pair])@W
        if not top and t[7]:continue
        mu=int(t[0])
        pts.append(((1-2*(xy&1))*mu,(1-2*(xy>>1))*mu,int(t[1]),int(t[2]),int(t[4])))
    return pareto(pts)
@lru_cache(None)
def coarse(top,D):
    pts=((0,)*5,)
    for xy in range(4):
        d=((D>>xy)&1)+2*((D>>(xy+4))&1)
        pts=pareto(tuple(x+y for x,y in zip(p,q)) for p in pts for q in local(top,xy,d))
    return pts

# Exact residual oracle. For each surviving domain D, the two x4-slices
# u,v on (z,x3) both have domain D x {+,-}, with values +/-1 there.
# Their Walsh columns outside J0 must vanish individually. Inside J0\J4
# their columns must agree. These two tests exactly implement ALL missing
# Walsh constraints on R, since its x4 channels are (u+v)/2 and (u-v)/2.
@lru_cache(None)
def slices(D):
    ix=[x for x in range(16) if D>>(x%8)&1]
    bits=np.arange(1<<len(ix),dtype=np.int32)
    a=(1-2*((bits[:,None]>>np.arange(len(ix),dtype=np.int32))&1)).astype(np.int16)
    z=a@W4[ix]
    mask=((z!=0)@(1<<np.arange(16,dtype=np.int32)))
    return z,mask

def arrayfront(A):
    if not len(A): return ()
    # Pack signed Chow vectors injectively, not their Walsh signatures.
    assert A.min()>=-32 and A.max()<=32
    key=(A.astype(np.int64)+32)@(1<<(7*np.arange(A.shape[1],dtype=np.int64)))
    keys=np.unique(key)
    B=(((keys[:,None]>>(7*np.arange(A.shape[1])))&127)-32).astype(np.int16)
    S=np.cumsum(B[:,::-1],axis=1,dtype=np.int16)
    idx=np.lexsort(S.T[::-1])[::-1];good=[]
    while len(idx):
        i=idx[0];good.append(tuple(map(int,B[i])))
        idx=idx[np.any(S[idx]>S[i],axis=1)]
    return tuple(good)

@lru_cache(None)
def exact(J0,J4,D):
    z,m=slices(D); z=z[(m&~J0)==0]
    if not len(z):return ()
    cols=[s for s in range(16) if (J0^J4)>>s&1]
    if cols:
        B=np.ascontiguousarray(z[:,cols],dtype=np.int8).view(np.dtype((np.void,len(cols)))).ravel()
        ix=np.argsort(B,kind="stable")
        starts=np.r_[0,np.flatnonzero(B[ix][1:]!=B[ix][:-1])+1]
        z=z[ix]
    else:starts=np.array([0])
    sizes=np.diff(np.r_[starts,len(z)])
    A=z[:,[1,2,4,8,0]]
    # Diagonal pairs simultaneously cover all size-one classes.
    diag=A.copy();diag[:,:4]*=2;diag[:,4]=0
    ans=set(arrayfront(diag))
    mid=(sizes>1)&(sizes<=64)
    if np.any(mid):
        ns=sizes[mid];ls=starts[mid]
        # Vectorize every ordered pair in the small equal-signature classes.
        for batch in np.array_split(np.arange(len(ns)),max(1,int((ns@ns)//400000)+1)):
            nsb=ns[batch];lsb=ls[batch]
            offsets=np.cumsum(nsb**2)-nsb**2
            j=np.arange(int(nsb@nsb))-np.repeat(offsets,nsb**2)
            step=np.repeat(nsb,nsb**2);beg=np.repeat(lsb,nsb**2)
            p=A[beg+j//step];q=A[beg+j%step]
            a=p+q;a[:,4]=p[:,4]-q[:,4]
            ans.update(arrayfront(a))
    for j in np.flatnonzero(sizes>64):
        C=A[starts[j]:starts[j]+sizes[j]]
        G=arrayfront(C)
        E=C.copy();E[:,4]*=-1
        H=arrayfront(E)
        ans.update(tuple(x+y for x,y in zip(p,q)) for p in G for q in H)
    return pareto(ans)

@lru_cache(None)
def charge(w,Q,d):
    st=[];b=0
    for v,q in zip(w,Q):
        b+=v
        if not q:continue
        while st and st[-1][0]*q>b*st[-1][1]:
            z,t=st.pop();b+=z;q+=t
        st.append((b,q));b=0
    if b:return False
    L=math.lcm(*(q for _,q in st))
    return d*sum(z*z*(L//q) for z,q in st)<=1024*L
@lru_cache(None)
def mixtures(ms):
    ans=[];seen=set()
    for d in range(1,7):
        for t in combinations_with_replacement(ms,d):
            if d>1 and math.gcd(*(t.count(s) for s in set(t)))>1:continue
            Q=tuple(sum((s>>i)&1 for s in t) for i in range(7))
            if (Q,d) not in seen:
                ans.append((t,Q,d));seen.add((Q,d))
    return ans
def certify(vs,ms):
    assert vs and all(min(w)>=0 for w in vs)
    todo=set(vs);proof=[]
    for t,Q,d in mixtures(ms):
        hit=sorted(w for w in todo if charge(w,Q,d))
        if hit:
            proof.append((t,hit));todo.difference_update(hit)
        if not todo:break
    return proof,sorted(todo)

cnt=Counter();digest=hashlib.sha256();res=[];pts=0
for K,ms in rows:
    top=bool(K>>28&1);hs=heavy((K>>32)&255,(K>>64)&255)
    vs=pareto(p+q for D,h in hs for p in coarse(top,D) for q in h)
    pf,rem=certify(vs,ms);deg=max(s.bit_count() for s in ms)
    if not rem:
        cnt[deg,"coarse"]+=1
        continue
    J0=K&65535;J4=(K>>16)&65535
    vs=pareto(p+q for D,h in hs for p in exact(J0,J4,D) for q in h)
    pf,rem=certify(vs,ms)
    cnt[deg,"exact residual" if rem else "exact exclusion"]+=1
    pts+=len(vs)
    if rem:res.append((hex(K),ms,rem))
    digest.update(json.dumps((hex(K),vs,pf),separators=(",",":")).encode()+b"\n")
print("counts by degree and method:",sorted(cnt.items()))
print("exact projected-frontier entries:",pts,"different exact joins:",exact.cache_info().currsize)
print("remaining attainable uncharged vectors:",sum(len(r[-1]) for r in res),"examples:",res[:4])
print("exact-refinement digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
