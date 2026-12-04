```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start = time.monotonic()
warnings.filterwarnings("ignore", category=OptimizeWarning)

# Next stratum after turn 6: {3,4} fits but {3,5} does not (indices 0..6).
# Given z=(x0,x1,x2), the Walsh polynomial splits as
#     R_z(x3,x4) + x5 h5(z) + x6 h6(z).
# Booleanity forces either an arbitrary Boolean R_z with both h's zero,
# or one signed heavy dictator with R_z identically zero.
V = np.array([[(s >> i).bit_count() for i in range(7)] for s in range(128)])
dn = [sum(1 << int(t) for t in np.flatnonzero(np.all(V <= v,axis=1))) for v in V]
up = [sum(1 << t for t in range(128) if dn[t] >> s & 1) for s in range(128)]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool; s=b.bit_length()-1; pool^=b
        yield from walk(pool&~up[s],K|dn[s])
def integerize(xs):
    fs=[Fraction(float(x)).limit_denominator(10000) for x in xs]
    d=math.lcm(*(x.denominator for x in fs))
    return np.array([x.numerator*(d//x.denominator) for x in fs],dtype=np.int64)

base=dn[24]|dn[64]
rows=[]; rejects=0
for K in walk(((1<<128)-1)&~up[40]&~base,base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    opt={"method":"highs-ds","options":{"threads":1}}
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),**opt)
    if lp.success:
        z=integerize(lp.x)
        assert np.min(z)>=0 and min(H@z)>0
        rows.append((K,ms))
    else:
        dl=linprog(np.zeros(len(H)),A_ub=H.T,b_ub=np.zeros(7),
                   A_eq=[np.ones(len(H))],b_eq=[1],**opt)
        assert dl.success
        y=integerize(dl.x)
        assert min(y)>=0 and max(y)>0 and max(y@H)<=0
        rejects+=1
print("exact chamber census:",len(rows),"realized,",rejects,"excluded",flush=True)

def pareto(points):
    # Reverse lexicographic sorting of suffix vectors permits a one-pass
    # maximal-elements scan. Signed Chow entries are fine at intermediate nodes.
    pairs=[]
    for w in set(points):
        z=0; suf=[]
        for a in reversed(w):
            z+=a; suf.append(z)
        pairs.append((tuple(suf),w))
    kept=[]
    for v,w in sorted(pairs,reverse=True):
        if not any(all(i<=j for i,j in zip(v,u)) for u,_ in kept):
            kept.append((v,w))
    return tuple(w for _,w in kept)

def wal(n):
    return np.array([[1-2*((s&x).bit_count()%2) for s in range(1<<n)]
                     for x in range(1<<n)],dtype=np.int32)
W=wal(3)
G=((np.arange(6561)[:,None]//(3**np.arange(8)))%3)-1
Z=G@W
ws=(Z!=0)@(1<<np.arange(8))
ps=(G!=0)@(1<<np.arange(8))
@lru_cache(None)
def peak(J):
    a=np.full(256,-1,dtype=np.int32)
    ok=(ws&~J)==0
    np.maximum.at(a,ps[ok],np.abs(Z[ok,0]))
    return tuple(map(int,a))
@lru_cache(None)
def heavy(J5,J6):
    a,b=peak(J5),peak(J6)
    ans=[]
    for D in range(256):
        free=255^D; p=free; pts=[]
        while True:
            if a[p]>=0 and b[free^p]>=0:
                pts.append((4*a[p],4*b[free^p]))
            if not p: break
            p=(p-1)&free
        if pts: ans.append((D,pareto(pts)))
    return tuple(ans)

# At each fixed (x0,x1) impose every forbidden Walsh coefficient of
# the restricted R table on (x2,x3,x4). This is necessary by downward
# closure. Its domain of nonzero values is already fixed by the two h's.
# Since {3,4} fits, only the triple can be forbidden on this slice.
@lru_cache(None)
def local(top,xy,d):
    cells=[[v for v in product((-1,1),repeat=4)] if d>>i&1
           else [(0,0,0,0)] for i in range(2)]
    pts=[]
    for u,v in product(*cells):
        t=np.array([p for pair in zip(u,v) for p in pair],dtype=np.int32)@W
        if not top and t[7]: continue
        mu=int(t[0])
        pts.append(((1-2*(xy&1))*mu,(1-2*(xy>>1))*mu,
                    int(t[1]),int(t[2]),int(t[4])))
    return pareto(pts)
@lru_cache(None)
def cheap(top,D):
    pts=((0,0,0,0,0),)
    for xy in range(4):
        d=((D>>xy)&1)+2*((D>>(xy+4))&1)
        pts=pareto(tuple(x+y for x,y in zip(p,q)) for p in pts for q in local(top,xy,d))
    return pts
@lru_cache(None)
def front(top,J5,J6):
    return pareto(p+q for D,h in heavy(J5,J6) for p in cheap(top,D) for q in h)

@lru_cache(maxsize=400000)
def charged(w,Q,d):
    # w/32 are Chow coordinates. Move nonnegative mass across zero
    # denominators to the right; replace consecutive decreasing w/Q
    # ratios by their pooled ratio. Both changes pay more for ordered r.
    st=[]; b=0
    for v,q in zip(w,Q):
        b+=v
        if not q: continue
        while st and st[-1][0]*q>b*st[-1][1]:
            z,t=st.pop(); b+=z; q+=t
        st.append((b,q)); b=0
    if b: return False
    L=math.lcm(*(q for _,q in st))
    return d*sum(z*z*(L//q) for z,q in st)<=1024*L
@lru_cache(None)
def terms(ms):
    ans=[]; seen=set()
    for d in range(1,7):
        for t in combinations_with_replacement(ms,d):
            if d>1 and math.gcd(*(t.count(s) for s in set(t)))>1: continue
            Q=tuple(sum((s>>i)&1 for s in t) for i in range(7))
            if (Q,d) not in seen:
                seen.add((Q,d)); ans.append((t,Q,d))
    return ans

cnt=Counter(); digest=hashlib.sha256(); leftovers=[]; npts=0
for K,ms in rows:
    top=bool(K>>28&1)
    J5=(K>>32)&255; J6=(K>>64)&255
    vs=front(top,J5,J6)
    # The relaxation is invariant under every independent input sign flip.
    # A negative entry cannot survive the final dominance test.
    assert vs and all(min(w)>=0 for w in vs)
    todo=set(vs); proof=[]
    for t,Q,d in terms(ms):
        hit=sorted(w for w in todo if charged(w,Q,d))
        if hit:
            proof.append((t,hit)); todo.difference_update(hit)
        if not todo: break
    deg=max(s.bit_count() for s in ms)
    cnt[deg,not todo]+=1; npts+=len(vs)
    if todo: leftovers.append((hex(K),ms,sorted(todo)))
    digest.update(json.dumps((hex(K),vs,proof),separators=(",",":")).encode()+b"\n")
print("degree : (fully certified, chambers)",{d:(cnt[d,True],cnt[d,True]+cnt[d,False])
       for d in sorted({s[0] for s in cnt})})
print("frontier entries incl. repeats:",npts,"different projected problems:",front.cache_info().currsize)
print("remaining chambers:",len(leftovers),"first three (vectors /32):",leftovers[:3])
print("digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
