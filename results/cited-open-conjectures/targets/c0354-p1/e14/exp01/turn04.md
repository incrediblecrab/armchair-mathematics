```python
from math import comb
from time import monotonic
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np

start = monotonic()
deadline = start + 255
def checktime():
    if monotonic() >= deadline:
        raise TimeoutError

def L(m,r):
    return sum(comb(m,i) for i in range(r+1))
def K(m,t):
    if t == 0:
        return 1 << m
    r,e = divmod(m-t,2)
    return (1 << e)*L(t+2*r,r)
@lru_cache(None)
def product(n,p,q):
    return max(K(m,p)*K(n-m,q) for m in range(p,n-q+1))

d = 17
S = np.arange(1<<d,dtype=np.int32)
P = np.zeros((len(S),d+1),dtype=np.int8)
for j in range(d):
    P[:,j+1] = P[:,j]+((S>>j)&1)
rank = P[:,-1].copy()
peak = (2*P-np.arange(d+1,dtype=np.int8)).max(axis=1)
def members(a,b):
    return S[peak >= np.maximum(2*a,2*rank+2*b-d)]
def inside(ys,a,b):
    return (P[ys,8]>=4+a) & (rank[ys]-P[ys,9]<=4-b)
def mat(xs,a,b,ys,c,e):
    need = np.maximum(a+c,rank[xs,None]+rank[ys]+b+e-d)
    ok = np.zeros(need.shape,dtype=bool)
    for j in range(a+c,d-b-e+1):
        ok |= P[xs,j,None]+P[ys,j]-j >= need
    return ok
def masks(ok):
    return [int.from_bytes(v.tobytes(),"little")
            for v in np.packbits(ok,axis=1,bitorder="little")]
def make_masks(xs,a,b,ys,c,e):
    return [m for j in range(0,len(xs),128)
            for m in masks(mat(xs[j:j+128],a,b,ys,c,e))]
def groups(ms):
    out = {}
    for i,m in enumerate(ms):
        out[m] = out.get(m,0) | (1<<i)
    return out
def indices(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

# Two lower layers that the previous candidates leave at their product
# counts, even when ALL demands on layers 33, 34 and 43 are dropped.
A = members(2,3)
R = np.array([int(format(int(x)^((1<<d)-1),"017b")[::-1],2) for x in A],
             dtype=np.int32)
assert np.array_equal(np.sort(R),members(3,2))
U = (1<<len(A))-1
own = make_masks(A,2,3,A,2,3)
assert all((m>>i)&1 for i,m in enumerate(own))
tw = list(groups(own).items())
G = nx.Graph()
G.add_nodes_from(range(len(tw)))
for i,(m,g) in enumerate(tw):
    for j,(n,k) in enumerate(tw[:i]):
        if m&k:
            assert m&k==k and n&g==g
            G.add_edge(i,j)
target = 666
Q = []
hist = Counter()
for q in nx.find_cliques(G):
    v = sum(tw[i][1] for i in q)
    k = v.bit_count()
    hist[k] += 1
    if k>=target:
        Q.append(v)
Q.sort(key=int.bit_count,reverse=True)
print("23 raw, true-twin classes, maximal cliques, retained >=666, maximum:",
      len(A),len(tw),sum(hist.values()),len(Q),max(hist),flush=True)

cross = make_masks(A,2,3,R,3,2)
assert cross == make_masks(R,3,2,A,2,3)
cls = list(groups(cross).items())
# In each fixed pair of maximal cliques both sides are internally complete.
# Across the sides a conflicting pair of neighborhood classes forces one
# entire class absent. All prunes are integer cardinality comparisons.
def eligible(X,Y,k):
    return sum(g&X for m,g in cls if g&X and (m&Y).bit_count()>=k)

@lru_cache(maxsize=60000)
def rectangle(X,Y,u,v):
    checktime()
    while True:
        if X.bit_count()<u or Y.bit_count()<v:
            return None
        xx = eligible(X,Y,v)
        yy = eligible(Y,xx,u)
        if xx==X and yy==Y:
            break
        X,Y = xx,yy
    choice = None
    for m,g in cls:
        xg = X&g
        if not xg or not (bad:=Y&~m):
            continue
        score = xg.bit_count()*bad.bit_count()
        if choice is None or score>choice[0]:
            choice = (score,xg,bad)
    if choice is None:
        return X,Y
    _,g,bad = choice
    # Either no selected vertex is in g, or every vertex in bad is absent.
    for xx,yy in sorted([(X&~g,Y),(X,Y&~bad)],
                        key=lambda z:min(z[0].bit_count()-u,z[1].bit_count()-v),reverse=True):
        if xx.bit_count()>=u and yy.bit_count()>=v:
            ans = rectangle(xx,yy,u,v)
            if ans is not None:
                return ans
    return None

@lru_cache(maxsize=6000)
def options(mask):
    return tuple(sorted({z for q in Q if (z:=q&mask).bit_count()>=target},
                        key=int.bit_count,reverse=True))

@lru_cache(maxsize=40000)
def support(ma,mr):
    checktime()
    left,right = options(ma),options(mr)
    if not left or not right:
        return None
    if len(left)>len(right):
        w = support_swapped(right,left,ma)
        return None if w is None else (w[1],w[0])
    return support_swapped(left,right,mr)

def support_swapped(left,right,other):
    for X in left:
        checktime()
        good = eligible(other,X,target)
        if good.bit_count()<target:
            continue
        for R0 in right:
            Y = R0&good
            if Y.bit_count()>=target:
                ans = rectangle(X,Y,target,target)
                if ans is not None:
                    return ans
    return None

base23 = sum(1<<i for i in np.flatnonzero(inside(A,2,3)).tolist())
base32 = sum(1<<i for i in np.flatnonzero(inside(R,3,2)).tolist())
assert base23.bit_count()==base32.bit_count()==target
assert all((own[i]&base23)==base23 and (cross[i]&base32)==base32 for i in indices(base23))
assert all((own[i]&base32)==base32 for i in indices(base32))
print("cross-neighborhood classes; product supplies both quotas:",len(cls),target,flush=True)

allkeys = [(a,b) for a in range(8) for b in range(8-a)]
keys = [(a,b) for a in range(5) for b in range(5) if a+b<8]
B = product(25,4,4)
base = {k:2*L(8,4-k[0])*L(8,4-k[1]) for k in keys}
w = {k:comb(4,k[0])*comb(4,k[1]) for k in keys}
def candidate(h):
    x = base.copy()
    x[3,3],x[3,4],x[4,3] = h,0,0
    x[0,4] += B+1-sum(w[k]*x[k] for k in keys)
    rows = []
    for i in range(5):
        for j in range(5):
            if i+j==0:
                continue
            for u in range(i+1):
                for v in range(j+1):
                    lhs = sum(comb(4-i,a-u)*comb(4-j,b-v)*x[a,b] for a,b in keys
                              if 0<=a-u<=4-i and 0<=b-v<=4-j)
                    rows.append(lhs<=product(25-i-j,4-i+2*u,4-j+2*v))
    return (h,x[0,4],sum(w[k]*x[k] for k in keys),sum(rows),
            all(x[k]<=product(17,2*k[0],2*k[1]) for k in keys))
print("new integer candidates (C33,C04,weight,proper rows passed of 224,layer caps passed):",
      [candidate(h) for h in (125,100,75,0)],flush=True)

# For each low layer count traces extendible to SOME simultaneous high
# clique. Different low traces may use different witnesses, so their total
# is an upper bound, not a construction. Dominance within one rank is
# used only to short-circuit testing when every maximal outsider fails.
def maximal_outsiders(a,b,ys):
    domain = set(map(int,ys))
    dom = set()
    for r in range(d+1):
        for f in range(9):
            for z in range(2):
                g = r-f-z
                if not 0<=g<=8 or (f>=4+a and g<=4-b):
                    continue
                x = (1<<f)-1 | (z<<8) | (((1<<g)-1)<<9)
                if x in domain:
                    dom.add(x)
    return np.array(sorted(dom),dtype=np.int32)

def check_witness(x,a,b,ans):
    X,Y = ans
    xs,ys = A[list(indices(X))],R[list(indices(Y))]
    assert len(xs)>=target and len(ys)>=target
    assert mat(xs,2,3,xs,2,3).all() and mat(ys,3,2,ys,3,2).all()
    assert mat(xs,2,3,ys,3,2).all()
    zz = np.array([x],dtype=np.int32)
    assert mat(zz,a,b,xs,2,3).all() and mat(zz,a,b,ys,3,2).all()

def projected_cap(a,b):
    ys = members(a,b)
    pin = inside(ys,a,b)
    count = int(pin.sum())
    reps = maximal_outsiders(a,b,ys)
    aa = make_masks(reps,a,b,A,2,3)
    rr = make_masks(reps,a,b,R,3,2)
    wins = []
    for x,ma,mr in zip(reps,aa,rr):
        if (ans:=support(ma,mr)) is not None:
            wins.append(int(x))
            if len(wins)==1:
                check_witness(int(x),a,b,ans)
    if not wins:
        return count,0,len(reps),0
    # For each (rank in first 8, central bit, rank in last 8) class,
    # its compressed representative in reps dominates all of its members.
    out = ys[~pin]
    f,z,g = P[out,8].astype(np.int32),(out>>8)&1,(rank[out]-P[out,9]).astype(np.int32)
    dominant = (1<<f)-1 | (z<<8) | (((1<<g)-1)<<9)
    out = out[np.isin(dominant,wins)]
    # Grouping preserves both cross neighborhoods: all witnesses have
    # j>=a+2 and j<=17-(b+2).
    f,g = a+2,b+2
    mid = (out>>f)&((1<<(d-f-g))-1)
    code = (mid*18+P[out,f])*18+(rank[out]-P[out,d-g])
    ix,n = np.unique(code,return_index=True,return_counts=True)[1:]
    good = 0
    for i in range(0,len(ix),128):
        checktime()
        zz = out[ix[i:i+128]]
        am,rm = make_masks(zz,a,b,A,2,3),make_masks(zz,a,b,R,3,2)
        good += sum(int(s) for s,ma,mr in zip(n[i:i+128],am,rm)
                    if support(ma,mr) is not None)
    return count+good,good,len(reps),len(wins)

caps = {}
order = [(0,4),(3,3),(3,4),(2,2),(2,3),(1,4),(0,3),(1,3),(1,2),(1,1),(0,2),(0,1),(0,0)]
order += [k for k in allkeys if k[0]<=k[1] and k not in order]
try:
    for a,b in order:
        checktime()
        cap,good,nrep,nwin = projected_cap(a,b)
        caps[a,b] = caps[b,a] = cap
        print("C23,C32 >=666: layer, certified cap, individually extendible outsiders,"
              " representatives tested/passed:",(a,b),cap,good,(nrep,nwin),flush=True)
except TimeoutError:
    print("TIME LIMIT: unfinished layers left unrestricted",flush=True)

# Apply the certified joint conflicts, including reflected ones, wherever
# their named layers exist. Distinguish branch exclusions from whole cases.
def layer_bound(a,b):
    return product(d,2*a,2*b)
cleared = 0
improved = 0
entire = []
sample = []
for p in range(3,48):
    for q in range(p,48):
        ks = [k for k in allkeys if k[0]<=p and k[1]<=q]
        b0 = product(p+q+d,p,q)
        ww = {k:comb(p,k[0])*comb(q,k[1]) for k in ks}
        old = sum(ww[k]*layer_bound(*k) for k in ks)
        branch = sum(ww[k]*min(layer_bound(*k),caps.get(k,1<<d)) for k in ks)
        if (p,q)==(4,4):
            print("target joint-branch upper bound / benchmark:",branch,b0,flush=True)
        if branch<=b0:
            cleared += 1
            if old>b0:
                improved += 1
                if len(sample)<8:
                    sample.append((p,q,branch,b0))
            alt = [old-ww[k]*max(0,layer_bound(*k)-665) for k in [(2,3),(3,2)]]
            if old>b0 and max(alt)<=b0:
                entire.append((p,q))
print("conditional on the reported smaller-slack layer maxima: joint branch <= product,"
      " newly versus independent layers, examples, entire new zero-top exclusions:",
      cleared,improved,sample,entire,flush=True)
```
