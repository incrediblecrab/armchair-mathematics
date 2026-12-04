```python
from math import comb
from time import monotonic
from functools import lru_cache
from collections import Counter
from pathlib import Path
import numpy as np
import networkx as nx
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

start = monotonic()
end = start + 263
def clock():
    if monotonic() > end:
        raise TimeoutError

d = 17
S = np.arange(1 << d, dtype=np.int32)
P = np.zeros((len(S),d+1),dtype=np.int8)
for j in range(d):
    P[:,j+1] = P[:,j]+((S>>j)&1)
rank = P[:,-1].copy()
peak = (2*P-np.arange(d+1,dtype=np.int8)).max(axis=1)
def members(a,b):
    return S[peak>=np.maximum(2*a,2*rank+2*b-d)]
def rc(x):
    return int(format(int(x)^((1<<d)-1),"017b")[::-1],2)
def meet(xs,a,b,ys,c,e):
    need = np.maximum(a+c,rank[xs,None]+rank[ys]+b+e-d)
    ok = np.zeros(need.shape,dtype=bool)
    for j in range(a+c,d-b-e+1):
        ok |= P[xs,j,None]+P[ys,j]-j >= need
    return ok
def pack(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def masks(xs,a,b,ys,c,e):
    return [pack(row) for i in range(0,len(xs),128)
            for row in meet(xs[i:i+128],a,b,ys,c,e)]
def indices(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
def groups(ms):
    ans = {}
    for i,m in enumerate(ms):
        ans[m] = ans.get(m,0) | 1<<i
    return list(ans.items())
def inside(xs,a,b,r):
    return (P[xs,2*r]>=a+r) & (rank[xs]-P[xs,2*r+1]<=8-r-b)

A = members(2,3)
D = np.array([rc(x) for x in A],dtype=np.int32)
own = masks(A,2,3,A,2,3)
tw = groups(own)
G = nx.Graph()
G.add_nodes_from(range(len(tw)))
for i,(m,g) in enumerate(tw):
    for j,(n,k) in enumerate(tw[:i]):
        if m&k:
            assert m&k==k and n&g==g
            G.add_edge(i,j)
Q = sorted((sum(tw[i][1] for i in q) for q in nx.find_cliques(G)),
           key=int.bit_count,reverse=True)
mx = Q[0].bit_count()
print("23/32 individual maximum, maximal cliques above cutoffs:",
      mx,[(t,sum(q.bit_count()>=t for q in Q)) for t in (400,475,500,525,550,600,625,650,666)],flush=True)

cross = masks(A,2,3,D,3,2)
assert cross==masks(D,3,2,A,2,3)
cl = groups(cross)
reps = [(g&-g).bit_length()-1 for m,g in cl]
conf = np.array([[not ((m>>j)&1) for j in reps] for m,g in cl],dtype=bool)
assert np.array_equal(conf,conf.T)
for m,g in cl:
    assert all((m&k)==0 or (m&k)==k for _,k in cl)
U = (1<<len(A))-1
# A non-product clique extends to one containing a 00 outsider: delete up
# to a early ones for a left deficit in layer (a,b), then pack left within
# its rank subject to at most 3 of the first 8 bits. Reflect for a right excess.
LZ = [(1<<min(3,r))-1 | (((1<<max(0,r-3))-1)<<8) for r in range(13)]
Z = sorted(set(LZ)|{rc(z) for z in LZ})
ZA = dict(zip(Z,masks(np.array(Z),0,0,A,2,3)))
ZD = dict(zip(Z,masks(np.array(Z),0,0,D,3,2)))
bench = [(r,pack(inside(A,2,3,r)),pack(inside(D,3,2,r))) for r in range(9)]
assert bench[4][1].bit_count()==bench[4][2].bit_count()==666

@lru_cache(maxsize=24000)
def classcounts(X):
    return np.array([(X&g).bit_count() for m,g in cl],dtype=np.int64)

@lru_cache(maxsize=30000)
def bip(X,Y,u,v):
    # For two internally complete pools, minimum weight deleted is exactly
    # a bipartite vertex cover. Extract the actual independent set from
    # the residual graph; use integer capacities only.
    wx,wy = classcounts(X),classcounts(Y)
    ix,iy = np.flatnonzero(wx),np.flatnonzero(wy)
    ex,ey = np.nonzero(conf[np.ix_(ix,iy)])
    if not len(ex):
        return X,Y
    n,m = len(ix),len(iy)
    sink = n+m+1
    inf = 1+u*X.bit_count()+v*Y.bit_count()
    aa = np.r_[np.zeros(n,dtype=int),1+ex,1+n+np.arange(m)]
    bb = np.r_[1+np.arange(n),1+n+ey,np.full(m,sink,dtype=int)]
    val = np.r_[u*wx[ix],np.full(len(ex),inf,dtype=np.int64),v*wy[iy]]
    graph = coo_matrix((val,(aa,bb)),shape=(sink+1,sink+1)).tocsr()
    ans = maximum_flow(graph,0,sink)
    res = (graph-ans.flow).tocsr()
    seen = {0}
    todo = [0]
    while todo:
        i = todo.pop()
        for k in range(res.indptr[i],res.indptr[i+1]):
            j = int(res.indices[k])
            if res.data[k]>0 and j not in seen:
                seen.add(j)
                todo.append(j)
    assert sink not in seen
    outx = X & sum(cl[i][1] for j,i in enumerate(ix) if j+1 in seen)
    outy = Y & sum(cl[i][1] for j,i in enumerate(iy) if n+j+1 not in seen)
    assert u*(X.bit_count()-outx.bit_count())+v*(Y.bit_count()-outy.bit_count())==ans.flow_value
    return outx,outy

@lru_cache(maxsize=1800)
def options(mask,k):
    pools = set()
    for q in Q:
        if q.bit_count()<k:
            break
        z = q&mask
        if z.bit_count()>=k:
            pools.add(z)
    ss = sorted(pools,key=int.bit_count,reverse=True)
    if len(ss)<=1200:
        tail = []
        for z in ss:
            if not any(z&t==z for t in tail):
                tail.append(z)
        ss = tail
    return ss

def verify(X,Y,z):
    xx,yy = A[list(indices(X))],D[list(indices(Y))]
    for x,a,b,y,c,e in [(xx,2,3,xx,2,3),(yy,3,2,yy,3,2),(xx,2,3,yy,3,2)]:
        for i in range(0,len(x),128):
            assert meet(x[i:i+128],a,b,y,c,e).all()
    if z is not None:
        assert not inside(np.array([z]),0,0,4)[0]
        assert not (X&~ZA[z] or Y&~ZD[z])

def solve(u,v,outsider):
    branches = Z if outsider else [None]
    best = -1
    witness = None
    tests = 0
    for z in branches:
        a,b = (ZA[z],ZD[z]) if z is not None else (U,U)
        for r,l,h in bench:
            X,Y = a&l,b&h
            w = u*X.bit_count()+v*Y.bit_count()
            if w>best:
                best,witness = w,(X,Y,z)
    seed = best
    for z in branches:
        clock()
        a,b = (ZA[z],ZD[z]) if z is not None else (U,U)
        lk = max(0,(best-v*mx)//u+1)
        rk = max(0,(best-u*mx)//v+1)
        left,right = options(a,lk),options(b,rk)
        if not left or not right:
            continue
        ymax = right[0].bit_count()
        for X in left:
            nx0 = X.bit_count()
            if u*nx0+v*ymax<=best:
                break
            for Y in right:
                if u*nx0+v*Y.bit_count()<=best:
                    break
                clock()
                xx,yy = bip(X,Y,u,v)
                tests += 1
                w = u*xx.bit_count()+v*yy.bit_count()
                if w>best:
                    best,witness = w,(xx,yy,z)
    X,Y,z = witness
    verify(X,Y,z)
    print("exact joint support (u,v,outsider,product seed,max,X size,Y size,00 anchor,pool pairs):",
          (u,v,outsider,seed,best,X.bit_count(),Y.bit_count(),z,tests),flush=True)
    return best

cuts = {}
try:
    for u,v,anchor in [(1,1,True),(1,1,False),(5,4,True),(4,3,True),(3,2,True),(2,1,True)]:
        cuts[u,v,anchor] = solve(u,v,anchor)
except TimeoutError:
    print("time limit: unfinished objective not used",flush=True)

def L(m,r):
    return sum(comb(m,i) for i in range(r+1))
def product(n,p,q):
    def K(m,t):
        if not t:
            return 1<<m
        r,e = divmod(m-t,2)
        return (1<<e)*L(t+2*r,r)
    return max(K(m,p)*K(n-m,q) for m in range(p,n-q+1))

# Test vectors below the previous C22 rigidity regime. Fix the two
# compensating layers last so all arithmetic and all 224 tests are exact.
ks = [(a,b) for a in range(5) for b in range(5) if a+b<8]
ix = {k:i for i,k in enumerate(ks)}
W = np.array([comb(4,a)*comb(4,b) for a,b in ks],dtype=np.int64)
base = np.array([2*L(8,4-a)*L(8,4-b) for a,b in ks])
B = product(25,4,4)
H = np.array([product(17,2*a,2*b) for a,b in ks])
rows,rhs = [],[]
for i in range(5):
    for j in range(5):
        if i+j==0:
            continue
        for u in range(i+1):
            for v in range(j+1):
                rows.append([comb(4-i,a-u)*comb(4-j,b-v) if 0<=a-u<=4-i and 0<=b-v<=4-j else 0
                             for a,b in ks])
                rhs.append(product(25-i-j,4-i+2*u,4-j+2*v))
rows,rhs = np.array(rows),np.array(rhs)
stats = Counter()
ex = {}
for i in (580,600,620,640,650,660,665):
    for j in (620,650,665,666,680,700,720,750,784):
        for h in (125,146):
            for k in ((0,4),(4,0),(0,0),(1,1),(0,2),(1,2),(2,1)):
                x = base.copy()
                for key,val in [((2,3),i),((3,2),j),((2,2),2599),((3,3),h),((3,4),9),((4,3),9)]:
                    x[ix[key]] = val
                n = ix[k]
                x[n] += (B+1-int(W@x)+W[n]-1)//W[n]
                if np.any(x>H) or np.any(rows@x>rhs):
                    continue
                assert int(W@x)>B
                killed = [(u,v,bd) for (u,v,o),bd in cuts.items() if o and
                          max(u*i+v*j,u*j+v*i)>bd]
                tag = "joint cut" if killed else "not excluded by these cuts"
                stats[tag] += 1
                ex.setdefault(tag,(i,j,h,k,int(x[n]),int(W@x),killed))
print("candidates satisfying strengthened slice filter and prior winner quotas:",dict(stats),ex,flush=True)

# For any other (p,q) at slack 17, a strict winner is outside radius
# four even if four is not its best product. The same cuts therefore
# bound its two named layers. Enumerate the tiny 2D integer master once.
anchcuts = [(u,v,b) for (u,v,o),b in cuts.items() if o]
feas = [(i,min([mx]+[(b-u*i)//v for u,v,b in anchcuts]+[(b-v*i)//u for u,v,b in anchcuts]))
        for i in range(mx+1)]
feas = [(i,j) for i,j in feas if j>=0]
ak = [(a,b) for a in range(8) for b in range(8-a)]
HH = {k:product(17,2*k[0],2*k[1]) for k in ak}
save = []
whole = []
for p in range(3,48):
    for q in range(p,48):
        wt = {k:comb(p,k[0])*comb(q,k[1]) for k in ak if k[0]<=p and k[1]<=q}
        c,e = wt[2,3],wt[3,2]
        gain = mx*(c+e)-max(c*i+e*j for i,j in feas)
        old = sum(v*HH[k] for k,v in wt.items())
        bench0 = product(p+q+17,p,q)
        if old>bench0 and old-gain<=bench0:
            whole.append((p,q,old-gain,bench0))
        if (p,q) in [(3,3),(4,4),(4,5),(8,10),(12,12),(20,25)]:
            save.append((p,q,gain,old-gain,bench0))
print("transfer (p,q,weight removed from independent bound,new upper,B):",save,
      "new whole exclusions versus independent bounds:",whole,flush=True)
print("handoff residual available at the specified path:",
      Path("/tmp/nested-slice17-hzla9m5j/residual.json").is_file(),flush=True)
```
