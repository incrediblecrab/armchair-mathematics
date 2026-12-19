```python
from math import comb
from time import monotonic
from functools import lru_cache
from collections import OrderedDict, Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

start = monotonic()
deadline = start + 263
def clock():
    if monotonic() >= deadline:
        raise TimeoutError

d = 17
N = 1 << d
S = np.arange(N, dtype=np.int32)
J = np.arange(d+1, dtype=np.int8)
P = np.zeros((N,d+1), dtype=np.int8)
for j in range(d):
    P[:,j+1] = P[:,j] + ((S >> j) & 1)
rank = P[:,-1].copy()
peak = (2*P-J).max(axis=1)
ks = [(a,b) for a in range(5) for b in range(5) if a+b<8]
ix = {k:i for i,k in enumerate(ks)}
ys = [S[peak >= np.maximum(2*a,2*rank+2*b-d)] for a,b in ks]
w = np.array([comb(4,a)*comb(4,b) for a,b in ks],dtype=np.int64)
def L(m,r):
    return sum(comb(m,i) for i in range(r+1))
def K(m,t):
    if not t:
        return 1 << m
    r,e = divmod(m-t,2)
    return (1 << e)*L(t+2*r,r)
@lru_cache(None)
def product(n,p,q):
    return max(K(m,p)*K(n-m,q) for m in range(p,n-q+1))
B = product(25,4,4)
base = np.array([2*L(8,4-a)*L(8,4-b) for a,b in ks])
H = np.array([product(d,2*a,2*b) for a,b in ks])
H[ix[2,2]],H[ix[3,3]] = 2599,125
assert w@base==B-2
prodrows = np.array([[int(((P[y,2*r]>=a+r) & (rank[y]-P[y,2*r+1]<=8-r-b)).sum())
                      for y,(a,b) in zip(ys,ks)] for r in range(9)])

rows, tight, safe = [],[],[]
for i in range(5):
    for j in range(5):
        if i+j==0:
            continue
        for u in range(i+1):
            for v in range(j+1):
                n,p,q = 25-i-j,4-i+2*u,4-j+2*v
                rows.append([comb(4-i,a-u)*comb(4-j,b-v) if 0<=a-u<=4-i and 0<=b-v<=4-j else 0
                             for a,b in ks])
                tight.append(product(n,p,q))
                safe.append(tight[-1] if u+v or min(p,q)<=1 else K(n,p)*K(n,q)//(1<<n))
assert len(rows)==224
for u,v,bd in [(1,1,1284),(5,4,5787),(4,3,4503),(3,2,3219),(2,1,1935)]:
    for s,t in [(u,v),(v,u)]:
        row = np.zeros(len(ks),dtype=np.int64)
        row[ix[2,3]],row[ix[3,2]] = s,t
        rows.append(row.tolist())
        tight.append(bd)
        safe.append(bd)
A = np.array(rows,dtype=np.int64)
cand = {}
m = len(ks)
# Minimize weighted distance to the product subject to the known joint cuts.
for label,R in [("strengthened",tight),("valid-upper",safe)]:
    R = np.array(R,dtype=np.int64)
    for h0,h1 in [(9,9),(12,13),(9,15)]:
        upper = H.copy()
        upper[ix[3,4]],upper[ix[4,3]] = h0,h1
        if h0>=11:
            upper[ix[4,0]]=min(upper[ix[4,0]],419)
        if h1>=11:
            upper[ix[0,4]]=min(upper[ix[0,4]],419)
        mat = np.vstack((np.c_[A,np.zeros_like(A)],np.r_[w,np.zeros(m)],
                         np.c_[np.eye(m),-np.eye(m)],np.c_[-np.eye(m),-np.eye(m)]))
        low = np.r_[np.full(len(A),-np.inf),B+1,np.full(2*m,-np.inf)]
        top = np.r_[R,B+36,base,-base]
        bounds = Bounds(np.zeros(2*m),np.r_[upper,np.full(m,np.inf)])
        for pw in (0,1):
            obj = np.r_[np.zeros(m),w**pw]
            ans = milp(obj,integrality=np.r_[np.ones(m),np.zeros(m)],bounds=bounds,
                       constraints=LinearConstraint(mat,low,top),options={"time_limit":3.0})
            if ans.x is not None:
                x = np.rint(ans.x[:m]).astype(np.int64)
                assert np.all(x>=0) and np.all(x<=upper) and np.all(A@x<=R) and B<int(w@x)<=B+36
                cand.setdefault(tuple(map(int,x)),label)
    if len(cand)>=4:
        break
print("distinct exactly checked candidates by filter:",dict(Counter(cand.values())),flush=True)
for x in list(cand)[:4]:
    print("candidate",cand[x],"weight",int(w@x),"rows",
          [[x[ix[a,b]] if (a,b) in ix else 0 for b in range(5)] for a in range(5)],flush=True)

# For fixed rank k, failure against y means that the entire prefix path of x
# lies weakly below P_complement(y)+need-1. The greatest such path is the
# first k elements of complement(y) union the first need-1 elements of y.
# A Gale-order zeta transform counts all eligible x below it simultaneously.
first = np.zeros((d+1,N),dtype=np.int32)
for t in range(1,d+1):
    rem = S ^ first[t-1]
    first[t] = first[t-1] | (rem & -rem)
moves = []
for i in range(d):
    for j in range(d-1,0,-1):
        f = S[((S>>j)&1 != 0) & ((S>>(j-1))&1 == 0) & (P[:,j]==i)]
        if len(f):
            moves.append((f,f-(1<<(j-1))))
def zeta(pool):
    out = np.zeros(N+1,dtype=np.int32)
    out[pool] = 1
    for f,t in moves:
        out[t] += out[f]
    return out

cache = OrderedDict()
cachebytes = 0
def failure_table(i,k):
    global cachebytes
    key = i,k
    if key in cache:
        cache.move_to_end(key)
        return cache[key][:2]
    a,b = ks[i]
    c,e = ks[k]
    y = ys[i]
    f,g = a+c,b+e
    code = (((y>>f)&((1<<(d-f-g))-1))*18+P[y,f])*18+rank[y]-P[y,d-g]
    _,at,back = np.unique(code,return_index=True,return_inverse=True)
    rep = y[at]
    ry = rank[rep]
    table = []
    for r in np.unique(rank[ys[k]]).tolist():
        need = np.maximum(f,r+ry+g-d)
        possible = need>np.maximum(0,r+ry-d)
        if not possible.any():
            continue
        pos = first[r,(N-1-rep) | first[np.maximum(0,need-1),rep]]
        table.append(np.where(possible,pos,N))
    tab = np.array(table,dtype=np.int32).reshape(len(table),len(at))
    back = back.astype(np.int32)
    sz = back.nbytes+tab.nbytes
    while cache and cachebytes+sz>90_000_000:
        cachebytes -= cache.popitem(last=False)[1][2]
    cache[key] = tab,back,sz
    cachebytes += sz
    return tab,back

def compatible_counts(i,k,tr,n):
    tab,back = failure_table(i,k)
    return n-tr[tab].sum(axis=0,dtype=np.int32)[back]
rng = np.random.default_rng(20261203)
for i,k in [(0,0),(0,ix[2,2]),(ix[2,2],0),(ix[1,2],ix[2,1]),(ix[3,4],ix[4,3])]:
    zz = rng.choice(ys[k],min(87,len(ys[k])),replace=False)
    zz.sort()
    t = compatible_counts(i,k,zeta(zz),len(zz))
    a,b = ks[i]
    c,e = ks[k]
    for j in rng.choice(len(ys[i]),min(20,len(ys[i])),replace=False):
        y = ys[i][j]
        raw = (P[y]+P[zz]-J).max(axis=1)>=np.maximum(a+c,rank[y]+rank[zz]+b+e-d)
        assert t[j]==raw.sum()
print("Gale-transform neighborhood counts checked against direct prefix tests",flush=True)

@lru_cache(maxsize=256)
def initial(i,z):
    y = ys[i]
    if z<0:
        return np.ones(len(y),dtype=bool)
    a,b = ks[i]
    return (P[y]+P[z]-J).max(axis=1)>=np.maximum(a,rank[y]+rank[z]+b-d)

def rc(z):
    return int(format((N-1)^z,"017b")[::-1],2)
left = [(1<<min(3,r))-1 | (((1<<max(0,r-3))-1)<<8) for r in range(13)]
anchors = sorted(set(left)|{rc(z) for z in left})

def peel(dem,z=-1,limit=8):
    # This is the quota-pruning step of a clique solver. Failure is exact;
    # reaching the fixed point without failure is NOT a feasibility claim.
    active = {i:initial(i,z).copy() for i in dem}
    order = sorted(dem,key=lambda i:(len(ys[i])/dem[i],len(ys[i])))
    if any(active[i].sum()<dem[i] for i in order):
        return True
    dirty = set(order)
    for rnd in range(limit):
        changed = set()
        for k in order:
            if k not in dirty:
                continue
            clock()
            pool = ys[k][active[k]]
            tr = zeta(pool)
            for i in order:
                counts = compatible_counts(i,k,tr,len(pool))
                keep = active[i] & (counts>=dem[k])
                if np.any(keep!=active[i]):
                    active[i] = keep
                    if int(keep.sum())<dem[i]:
                        return True
                    changed.add(i)
        if not changed:
            break
        dirty = changed
    return False

memo = {}
def test(dem,allow_anchor,limit=8):
    key = tuple(sorted(dem.items())),allow_anchor,limit
    if key not in memo:
        if not dem:
            return False
        if not allow_anchor and any(all(row[i]>=v for i,v in dem.items()) for row in prodrows):
            return False
        rejected = peel(dem,limit=limit)
        if not rejected and allow_anchor:
            rejected = all(peel(dem,z,limit) for z in anchors)
        memo[key] = rejected
    return memo[key]

learned = []
try:
    for x,label in cand.items():
        clock()
        if any(all(x[i]>=v for i,v in core.items()) for core,anch in learned):
            continue
        full = {i:v for i,v in enumerate(x) if v}
        for anch in (False,True):
            if test(full,anch):
                print("full candidate certified infeasible; outsider assumption needed by this test:",
                      anch,"elapsed",round(monotonic()-start,1),flush=True)
                core = full.copy()
                for i in sorted(full,key=lambda i:-len(ys[i])):
                    reduced = {j:v for j,v in core.items() if i!=j}
                    if test(reduced,anch):
                        core = reduced
                print("irredundant for pruning oracle:",[(ks[i],v) for i,v in core.items()],
                      "outsider",anch,flush=True)
                learned.append((core.copy(),anch))
                if len(core)<=5:
                    for i in list(core):
                        lo,hi = 1,core[i]
                        while lo<hi:
                            mid = (lo+hi)//2
                            if test({**core,i:mid},anch):
                                hi = mid
                            else:
                                lo = mid+1
                        core[i] = lo
                    learned[-1] = core.copy(),anch
                    print("weakened certified conflict:",[(ks[i],v) for i,v in core.items()],
                          "outsider",anch,flush=True)
                break
        else:
            print("not resolved by simultaneous quota peeling, weight",int(w@x),flush=True)
except TimeoutError:
    print("time limit; no inference from unfinished tests",flush=True)
print("distinct candidates rejected by the completed reusable conflicts:",
      sum(any(all(x[i]>=v for i,v in core.items()) for core,anch in learned) for x in cand),
      "of",len(cand),"completed conflicts",len(learned),flush=True)
```
