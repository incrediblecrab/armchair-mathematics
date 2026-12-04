```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start = time.monotonic()
warnings.filterwarnings("ignore", category=OptimizeWarning)

# Disjoint next stratum: {3,5} fits and {4,5} does not (zero-based).
# Heavy coordinates 4,5,6 are pairwise incompatible. Fix ONE of the
# four cheap bits. Compute the exact Boolean mean-and-singleton frontier
# of the remaining six-bit restriction, not a bounded-table relaxation.
V = np.array([[(s >> i).bit_count() for i in range(7)] for s in range(128)])
dn = [sum(1 << int(t) for t in np.flatnonzero(np.all(V <= v,axis=1))) for v in V]
up = [sum(1 << t for t in range(128) if dn[t] >> s & 1) for s in range(128)]
def walk(pool,K):
    yield K
    while pool:
        b=pool&-pool; s=b.bit_length()-1; pool^=b
        yield from walk(pool&~up[s],K|dn[s])
def ints(xs):
    fs=[Fraction(float(x)).limit_denominator(10000) for x in xs]
    d=math.lcm(*(x.denominator for x in fs))
    return np.array([x.numerator*(d//x.denominator) for x in fs],dtype=np.int64)
base=dn[40]|dn[64]
rows=[]; rejects=0
for K in walk(((1<<128)-1)&~up[48]&~base,base):
    ms=tuple(s for s in range(128) if up[s]&K==1<<s)
    ns=[s for s in range(128) if dn[s]&~K==1<<s]
    H=(V[ns,None,:]-V[np.array(ms)[None,:],:]).reshape(-1,7)
    opt={"method":"highs-ds","options":{"threads":1}}
    lp=linprog(np.zeros(7),A_ub=-H,b_ub=-np.ones(len(H)),**opt)
    if lp.success:
        z=ints(lp.x)
        assert min(z)>=0 and min(H@z)>0
        rows.append((K,ms))
    else:
        dl=linprog(np.zeros(len(H)),A_ub=H.T,b_ub=np.zeros(7),
                   A_eq=[np.ones(len(H))],b_eq=[1],**opt)
        assert dl.success
        y=ints(dl.x)
        assert min(y)>=0 and max(y)>0 and max(y@H)<=0
        rejects+=1
print("exact chamber census:",len(rows),"realized,",rejects,"infeasible",flush=True)

def pareto(points):
    pairs=[]
    for w in set(points):
        z=0; v=[]
        for x in reversed(w):
            z+=x; v.append(z)
        pairs.append((tuple(v),w))
    kept=[]
    for v,w in sorted(pairs,reverse=True):
        if not any(all(i<=j for i,j in zip(v,u)) for u,_ in kept):
            kept.append((v,w))
    return tuple(w for _,w in kept)

# For fixed remaining cheap assignment z in the 3-cube, the three-heavy
# restriction is constant or a signed dictator. Its four ternary channels
# have domains partitioning the eight points. On any channel its allowed
# three-variable Walsh columns are exactly the corresponding link.
W=np.array([[1-2*((s&x).bit_count()%2) for s in range(8)] for x in range(8)])
tab=(np.arange(6561)[:,None]//(3**np.arange(8)))%3-1
Z=tab@W
ws=(Z!=0)@(1<<np.arange(8))
ps=(tab!=0)@(1<<np.arange(8))

@lru_cache(None)
def low(J,i):
    a={}
    for ix in np.flatnonzero((ws&~J)==0):
        v=list(map(int,np.abs(Z[ix,[1,2,4]])))
        v.insert(i,abs(int(Z[ix,0])))
        a.setdefault(int(ps[ix]),set()).add(tuple(v))
    return tuple((p,pareto(v)) for p,v in a.items())

@lru_cache(None)
def high(J):
    a=np.full(256,-1,dtype=np.int16)
    ok=(ws&~J)==0
    np.maximum.at(a,ps[ok],np.abs(Z[ok,0]))
    return tuple(map(int,a))

@lru_cache(None)
def heavy(links,free):
    if not links:
        return ((),) if not free else ()
    peaks=high(links[0]); p=free; pts=[]
    while True:
        if peaks[p]>=0:
            pts.extend((peaks[p],)+w for w in heavy(links[1:],free^p))
        if not p:break
        p=(p-1)&free
    return pareto(pts)

@lru_cache(None)
def front(i,J,links):
    # For a slice, |mean| occupies the position i of the fixed input.
    # All other entries are absolute singleton coefficients. These signs
    # can be aligned jointly by reflecting all channels' cheap inputs and
    # negating channels separately, preserving the partition and Walsh zeros.
    return pareto(v+w for p,vs in low(J,i) for w in heavy(links,255^p) for v in vs)

mappings=[[(s% (1<<i)) + ((s>>i)<<(i+1)) for s in range(8)] for i in range(4)]
def getfront(K,i):
    def link(b):
        return sum(((K>>(s|b))&1)<<j for j,s in enumerate(mappings[i]))
    return front(i,link(0),tuple(link(1<<j) for j in (4,5,6)))

# The original weighted Chow objective is the average over the two
# restrictions of (signed r_i * slice mean + slice singleton objective).
# Each restriction is legal since K is downward closed. Thus bounding
# every vertex from ANY ONE i suffices, even if not all slice pairs glue.
@lru_cache(maxsize=600000)
def charged(w,Q,d):
    st=[]; b=0
    for v,q in zip(w,Q):
        b+=v
        if not q:continue
        while st and st[-1][0]*q>b*st[-1][1]:
            z,t=st.pop(); b+=z; q+=t
        st.append((b,q)); b=0
    if b:return False
    L=math.lcm(*(q for _,q in st))
    return d*sum(z*z*(L//q) for z,q in st)<=64*L
@lru_cache(maxsize=20000)
def mixtures(ms,d):
    ans=[]
    for t in combinations_with_replacement(ms,d):
        if d>1 and math.gcd(*(t.count(s) for s in set(t)))>1:continue
        Q=tuple(sum((s>>i)&1 for s in t) for i in range(7))
        ans.append((t,Q))
    return ans
def certify(vs,ms):
    todo=set(vs); pf=[]
    for d in range(1,7):
        for t,Q in mixtures(ms,d):
            hit=sorted(w for w in todo if charged(w,Q,d))
            if hit:
                pf.append((t,hit)); todo.difference_update(hit)
            if not todo:return pf,[]
    return pf,sorted(todo)

cnt=Counter(); fixed=Counter(); residual=[]; digest=hashlib.sha256()
for K,ms in rows:
    deg=max(s.bit_count() for s in ms)
    misses=[]
    for i in range(4):
        vs=getfront(K,i)
        assert vs
        pf,rem=certify(vs,ms)
        if not rem:
            fixed[i]+=1; cnt[deg,True]+=1
            digest.update(json.dumps((hex(K),i,vs,pf),separators=(",",":")).encode()+b"\n")
            break
        misses.append(rem)
    else:
        cnt[deg,False]+=1; residual.append((hex(K),ms,misses))
print("degree : (fully certified, chambers)",{d:(cnt[d,True],cnt[d,True]+cnt[d,False])
       for d in sorted({s[0] for s in cnt})})
print("successful fixed coordinate (first applicable):",sorted(fixed.items()))
print("residual chambers:",len(residual),"distinct slice frontiers:",front.cache_info().currsize)
print("first residuals (maxima; one uncharged slice numerator /8 per split):",
      [(k,ms,[v[0] for v in vs]) for k,ms,vs in residual[:4]])
print("certificate SHA256:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
