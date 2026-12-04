```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start=time.monotonic()
warnings.filterwarnings("ignore",category=OptimizeWarning)
opt=dict(method="highs-ds",options={"threads":1})

# Whole remaining degree-five stratum. A minimal seven-input hit has
# positive aligned singletons w_i/16 by the restriction argument. Since
# the septuple Fourier coefficient is zero, sum w_i <= 30 follows from
# E|sum x_i + prod x_i| = 30/16. In particular we need not enumerate
# arbitrary Chow vectors of the seven-bit cube.
V=np.array([[(s>>i).bit_count() for i in range(7)] for s in range(128)])
dn=[sum(1<<int(t) for t in np.flatnonzero(np.all(V<=v,axis=1))) for v in V]
up=[sum(1<<t for t in range(128) if dn[t]>>s&1) for s in range(128)]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool;s=b.bit_length()-1;pool^=b
        yield from walk(pool&~up[s],K|dn[s])
def bits(k):
    while k:
        v=k&-k;yield v.bit_length()-1;k^=v
base=dn[31]|dn[64]
rows=[]
for K in walk(((1<<128)-1)&~up[63]&~base,base):
    ms=tuple(s for s in bits(K) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),**opt)
    if lp.success:
        z=[Fraction(float(x)).limit_denominator(10000) for x in lp.x]
        den=math.lcm(*(t.denominator for t in z))
        v=np.array([int(t*den) for t in z])
        assert min(v)>=0 and min(H@v)>0
        # Enlarge only the support ideal, never the masks used for paying.
        # Sorting the first five Chow coordinates increases gain for ordered
        # r, and is legal in this S5-invariant enlargement. Its four links
        # are characterized exactly by their maximum cardinalities.
        typ=tuple(max(((s&31).bit_count() for s in bits(K) if s>>5==b),default=-1)
                  for b in range(4))
        rows.append((K,ms,typ))
assert len(rows)==12903
types=Counter(t for _,_,t in rows)
print("quintic chambers:",len(rows),"symmetric upper ideals:",len(types),flush=True)

def tuples(total,last=1,k=5):
    if not k:
        for a in range(1,total):
            for b in range(1,total-a+1):
                yield (a,b)
        return
    for v in range(last,(total-2)//k+1):
        for t in tuples(total-v,v,k-1):yield (v,)+t

U=np.array(list(tuples(30)),dtype=np.int16)
W=np.array([[1-2*((s&x).bit_count()%2) for x in range(64)] for s in range(128)],dtype=np.int64)
single=W[[1<<i for i in range(7)]]
assert np.abs(single.sum(0)+W[127]).sum()==120
normals=np.array([u+(a,b) for u in combinations_with_replacement(range(3),5)
                  for a,b in product(range(5),repeat=2) if math.gcd(*u,a,b)==1],dtype=np.int64)
field=normals@single
# Unconditional bounds after sorting ALL seven numerators are useful
# even when the last two positions were not sorted relative to the rest.
us=np.array(list(combinations_with_replacement(range(4),7)),dtype=np.int64)
us=us[np.any(us!=0,axis=1)]
score=us@single
b0=score*W[127]
b0.sort(axis=1)
cap0=np.abs(b0-b0[:,31,None]).sum(1)//4
sortedU=np.sort(U,axis=1)
keep=np.ones(len(U),dtype=bool)
for j in range(0,len(us),24):
    keep &= np.all(sortedU@us[j:j+24].astype(np.int16).T<=cap0[j:j+24],axis=1)
U=U[keep]
objectives=U@normals.astype(np.int16).T
print("universal sorted-prefix numeric candidates:",len(U),"integer normals:",len(normals),flush=True)

def frontier(A):
    if not len(A):return ()
    S=np.cumsum(A[:,::-1],axis=1,dtype=np.int16)
    ix=np.lexsort(S.T[::-1])[::-1];good=[]
    while len(ix):
        i=ix[0];good.append(tuple(map(int,A[i])))
        ix=ix[np.any(S[ix]>S[i],axis=1)]
    return tuple(good)

dualhash=hashlib.sha256()
@lru_cache(None)
def vertices(t):
    F=[s for s in range(1,128) if s.bit_count()%2 and (s&31).bit_count()>t[s>>5]]
    Z=W[F]
    # First propose all duals by batched exact integer median descent.
    # Improve a bound by LP only when some as-yet-admissible lattice
    # point actually saturates the descent bound. At no stage is a
    # floating objective accepted as a proof.
    A=field*32
    for it in range(8):
        old=int(np.abs(A).sum())
        for s in (F if it%2==0 else reversed(F)):
            B=A*W[s];B.partition((31,32),axis=1)
            lo=B[:,31];hi=B[:,32]
            v=np.where(lo>0,lo,np.minimum(hi,0))
            A-=v[:,None]*W[s]
        if int(np.abs(A).sum())==old:break
    cap=np.abs(A).sum(1)//128
    d5=max(1+t[1],2+t[3]);d6=max(1+t[2],2+t[3])
    ok=(U[:,5]%(1<<(5-d5))==0)&(U[:,6]%(1<<(5-d6))==0)
    for j in range(0,len(normals),32):
        ok &= np.all(objectives[:,j:j+32]<=cap[j:j+32],axis=1)
    if not ok.any():return ()
    ix=np.flatnonzero(ok)
    for j in np.flatnonzero(objectives[ix].max(0)>=cap-1):
        lp=linprog(-field[j],A_eq=Z,b_eq=np.zeros(len(F)),bounds=(-1,1),**opt)
        assert lp.success
        d=1<<18
        y=np.rint(d*lp.eqlin.marginals).astype(np.int64)
        h=int(np.abs(d*field[j]+y@Z).sum())//(4*d)
        if h<cap[j]:
            cap[j]=h
            ix=ix[objectives[ix,j]<=h]
            dualhash.update(json.dumps((t,int(j),y.tolist(),h)).encode()+b"\n")
            if not len(ix):break
    return frontier(U[ix])

@lru_cache(maxsize=400000)
def charged(w,Q,d):
    st=[];b=0
    for x,q in zip(w,Q):
        b+=x
        if not q:continue
        while st and st[-1][0]*q>b*st[-1][1]:
            z,t=st.pop();b+=z;q+=t
        st.append((b,q));b=0
    if b:return False
    L=math.lcm(*(q for _,q in st))
    return d*sum(z*z*(L//q) for z,q in st)<=256*L
@lru_cache(None)
def qvec(t):return tuple(sum(a*((s>>i)&1) for s,a in t) for i in range(7))
@lru_cache(maxsize=150000)
def coverage(typ,t):
    Q=qvec(t);d=sum(a for _,a in t)
    return sum(1<<j for j,w in enumerate(vertices(typ)) if charged(w,Q,d))
def combos(ms):
    for s in ms:yield ((s,1),)
    for a,b in [(1,1),(1,3),(3,1),(1,2),(2,1),(2,3),(3,2)]:
        for m,n in combinations(ms,2):yield ((m,a),(n,b))
    for ss in combinations(ms,3):yield tuple((s,1) for s in ss)
    if len(ms)>3:yield tuple((s,1) for s in ms)
cnt=Counter();by=Counter();res=[];pfhash=hashlib.sha256();ex=Counter()
for K,ms,t in sorted(rows,key=lambda x:(x[2],x[0])):
    vs=vertices(t);rem=(1<<len(vs))-1;pf=[]
    for c in combos(ms):
        hit=rem&coverage(t,c)
        if hit:pf.append((c,hex(hit)));rem^=hit
        if not rem:break
    cnt[bool(rem)]+=1;by[t[3],bool(rem)]+=1
    if rem:
        ex[t]+=1
        if len(res)<6:res.append((hex(K),ms,t,[vs[j] for j in list(bits(rem))[:2]]))
    pfhash.update(json.dumps((hex(K),t,vs,pf,hex(rem)),separators=(",",":")).encode()+b"\n")
print("seven-active degree-five minimal-hit test: certified",cnt[False],"remaining",cnt[True])
print("degree of the joint heavy link : (certified,total)",
      {e:(by[e,False],by[e,False]+by[e,True]) for e in sorted({i for i,b in by})})
print("frontier sizes:",sorted(Counter(len(vertices(t)) for t in types).items()))
print("first residuals (K,maxima,enlarged type,possible numerators /16):",res)
print("dual digest:",dualhash.hexdigest(),"coverage digest:",pfhash.hexdigest(),
      "seconds:",round(time.monotonic()-start,1))
```
