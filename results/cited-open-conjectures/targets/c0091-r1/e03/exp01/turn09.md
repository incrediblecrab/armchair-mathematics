```python
import itertools as I
import time, base64, zlib
from collections import defaultdict, deque, Counter
import numpy as np
from pysat.solvers import Glucose4

# Grow a connected five-terminal cap from a pentagon. A rung selects two
# terminals, attaches one new vertex to each, and joins the two new vertices;
# these replace the selected terminals. Every resulting cap is also obtained
# by deleting an induced P3 from a simple cubic parent (attach its five
# remaining incidences bijectively to the terminals).
start = time.monotonic()
K = range(4)
S = list(I.permutations(K, 2))
idx = {s:i for i,s in enumerate(S)}
Q = 12**5
pw = np.array([12**j for j in range(5)], dtype=np.int32)
raw = np.arange(Q, dtype=np.int32)
digits = (raw[:,None] // pw % 12).astype(np.int8)
canonical = raw.copy()
for f in I.permutations(K):
    remap = np.array([idx[f[a],f[b]] for a,b in S], dtype=np.int32)
    canonical = np.minimum(canonical, remap[digits] @ pw)
rep, lookup = np.unique(canonical, return_inverse=True)
N = len(rep)
assert N == 10376
D = digits[rep]
x,y = np.array(S, dtype=np.int8)[D].transpose(2,0,1)
# A cut state at wire i is (x_i,y_i), the cap-side and outer-side
# vertex colours. Both colours are needed to check an added rung.
pairs = list(I.combinations(range(5), 2))
succ = {}
for i,j in pairs:
    good = y[:,i] != y[:,j]
    out = np.full((N,4), N, dtype=np.int32)
    rows = np.flatnonzero(good)
    old = rep[rows] - D[rows,i].astype(np.int32)*pw[i] - D[rows,j].astype(np.int32)*pw[j]
    def ends(h,other):
        admissible = (np.arange(4)[None,:] != y[rows,h,None]) & np.where(
            x[rows,h,None] == y[rows,other,None],
            np.arange(4)[None,:] != x[rows,h,None],
            (np.arange(4)[None,:] == x[rows,h,None]) |
            (np.arange(4)[None,:] == y[rows,other,None]))
        assert np.all(admissible.sum(axis=1)==2)
        new = np.nonzero(admissible)[1].reshape(-1,2)
        ids = np.array([[idx.get((a,b),-1) for b in K] for a in K], dtype=np.int32)
        return ids[y[rows,h,None],new]
    aa,bb = ends(i,j),ends(j,i)
    for h,(a,b) in enumerate(I.product(range(2),repeat=2)):
        out[rows,h] = lookup[old + pw[i]*aa[:,a] + pw[j]*bb[:,b]]
    succ[i,j] = out

perms = list(I.permutations(range(5)))
sym = np.array([lookup[D[:,p].astype(np.int32) @ pw] for p in perms],dtype=np.int16)
assert all(np.unique(p).size==N for p in sym)
O = [(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
PAT = sorted((p for p in I.product(K,repeat=5) if all(p[i]!=p[i-1] for i in range(5))
              and tuple(dict.fromkeys(p))==tuple(range(len(set(p))))), key=lambda p:(-len(set(p)),p))
assert len(O)==12 and len(PAT)==10

def pent(c,t,o):
    ok = np.ones(N,dtype=bool)
    for s,j in enumerate(o):
        a,b = c[:,o[s-1]],c[:,o[(s+1)%5]]
        ok &= (c[:,j]!=a) & np.where(a==b,t[:,j]!=a,(t[:,j]==a)|(t[:,j]==b))
    return ok

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def pre(a,ij):
    return np.append(a,False)[succ[ij]].any(axis=1)

top = pent(y,x,tuple(range(5)))
bottom = [(o,bits(pent(x,y,o))) for o in O]
print("four-colour boundary orbits",N,"initial accepting orbits",int(top.sum()),
      "bottom cyclic orders",len(bottom),flush=True)

def graph(o,path):
    A=[[] for _ in range(5)]
    def join(u,v):
        A[u].append(v); A[v].append(u)
    for h,v in enumerate(o): join(v,o[h-1])
    ports=list(range(5))
    # The inverse-image calculation visits rungs from the outer pentagon
    # towards the cap. Build the actual graph in the opposite direction.
    for i,j in reversed(path):
        a,b=len(A),len(A)+1
        A.extend([[],[]])
        join(ports[i],a); join(ports[j],b); join(a,b)
        ports[i],ports[j]=a,b
    n=len(A)
    A.extend([[] for _ in range(5)])
    for i in range(5):
        join(n+i,n+(i+1)%5); join(n+i,ports[i])
    assert all(len(set(r))==len(r)==3 and v not in r for v,r in enumerate(A))
    return [sorted(r) for r in A],n

def cnf(A,k):
    F=[]
    for v,row in enumerate(A):
        X=[1+k*v+a for a in range(k)]
        F.append(X)
        F.extend([-a,-b] for a,b in I.combinations(X,2))
        for w in row:
            if w>v: F.extend([-a,-(a+k*(w-v))] for a in X)
        u,w,z=[1+k*t for t in row]
        F.extend([-u-a,-w-a,-z-a] for a in range(k))
        F.extend([-u-a,-w-b,-z-c] for a,b,c in I.permutations(range(k),3))
    return F

def witness(s,A,k):
    m=s.get_model()
    c=[next(a for a in range(k) if m[k*v+a]>0) for v in range(len(A))]
    for v,row in enumerate(A):
        seen={c[w] for w in row}
        assert len(seen)==2 and c[v] not in seen
    return c

def direct(o,path,expected):
    A,n=graph(o,path)
    with Glucose4(bootstrap_with=cnf(A,5)) as s:
        rainbow=s.solve(assumptions=[1+5*(n+i)+i for i in range(5)])
        if rainbow: w=witness(s,A,5)
    F=cnf(A,4)
    with Glucose4(bootstrap_with=F) as s:
        for p in PAT:
            if s.solve(assumptions=[1+4*(n+i)+p[i] for i in range(5)]):
                c=witness(s,A,4)
                assert [c[n+i] for i in range(5)]==list(p)
                found=True
                break
        else: found=False
        assert found==expected
    if rainbow and not found:
        with Glucose4(bootstrap_with=F,with_proof=True) as s:
            assert not s.solve()
            pf=s.get_proof()
        print("HIT adjacency",A,"five",w,"unfixed four clauses",len(F),"DRAT lines",len(pf),flush=True)
        print("DRAT zlib/base64",base64.b64encode(zlib.compress(('\n'.join(pf)+'\n').encode())).decode(),flush=True)
        raise SystemExit
    return rainbow,found

controls=Counter()
for path in [(),((0,1),),((0,2),(1,3)),((2,4),(1,4),(0,3)),((0,4),(2,3),(1,2),(0,1))]:
    a=top
    for ij in path: a=pre(a,ij)
    M=bits(a)
    for o,B in bottom:
        controls[direct(o,path,bool(M&B))]+=1
print("independent closed-graph SAT controls (rainbow,four)",dict(controls),flush=True)

# Search for an induction certificate: a family of boundary requirements
# containing the top and invariant under inverse rung transitions up to
# taking supersets. Port permutations are allowed because every rung pair
# and every bottom cyclic order is tested. Using only four-colour states
# proves a stronger negative result IF all bottom intersections are nonempty.
sample=np.random.default_rng(413).choice(N,128,replace=False)
by_size=defaultdict(list)
known=set()
queue=deque()
recs=[]
hist=Counter()
min_inter=N
bad=[]
def covered(M,sm):
    if M in known: return True
    neg=~M; negsm=~sm; size=M.bit_count()
    for n,vals in by_size.items():
        if n>=size: continue
        for small,v in vals:
            if not (small&negsm) and not (v&neg): return True
    return False

def insert(a,path):
    global min_inter
    M=bits(a)
    if covered(M,bits(a[sample])): return False
    for o,B in bottom:
        k=(M&B).bit_count()
        min_inter=min(min_inter,k)
        if not k:
            rb,_=direct(o,path,False)
            bad.append((o,path,rb))
            if len(bad)<=5: print("four-empty bottom",o,"rungs outside-in",path,"rainbow",rb,flush=True)
    imgs=a[sym]
    ls=by_size[M.bit_count()]
    pk=np.packbits(imgs,axis=1,bitorder='little')
    sk=np.packbits(imgs[:,sample],axis=1,bitorder='little')
    for r,s in zip(pk,sk):
        val=int.from_bytes(r.tobytes(),'little')
        if val not in known:
            known.add(val)
            ls.append((int.from_bytes(s.tobytes(),'little'),val))
    queue.append((a,path))
    recs.append(path)
    hist[len(path)]+=1
    return True

insert(top,())
steps=0
last_depth=-1
while queue and time.monotonic()-start<225 and len(known)<85000:
    a,path=queue.popleft()
    if len(path)!=last_depth:
        last_depth=len(path)
        print("expanding depth",last_depth,"representatives",len(recs),"oriented sets",len(known),
              "pending",len(queue)+1,"seconds",round(time.monotonic()-start,1),flush=True)
    for ij in pairs:
        insert(pre(a,ij),path+(ij,))
        steps+=1
print("fixed point reached",not queue,"transitions checked",steps,"representatives by discovery depth",
      sorted(hist.items()),"oriented sets",len(known),"pending",len(queue),
      "smallest intersection with bottom",min_inter,"four-empty representative/order pairs",len(bad),
      "seconds",round(time.monotonic()-start,1),flush=True)
if not queue and not bad:
    print("ALL LENGTHS: every two-pentagon graph with any intervening sequence of two-wire rungs and any matching order has a proper 2-homogeneous four-colouring.",flush=True)
    if len(recs)<=80: print("induction representatives (outside-in rung pairs)",recs,flush=True)
```
