```python
from math import comb
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
import networkx as nx
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

start = monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@lru_cache(None)
def L(n,k):
    return sum(C(n,i) for i in range(k+1))
def kat(n,t):
    r,e = divmod(n-t,2)
    return (1<<e)*L(t+2*r,r) if t else 1<<n
@lru_cache(None)
def prod(d,p,q):
    if min(p,q)==0:
        return kat(d+p+q,max(p,q))
    s,e = divmod(d,2)
    return (1<<e)*max(L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))
def layerkeys(s):
    return [(a,b) for a in range(s+1) for b in range(s-a+1)]

# If a>=1, collapse the first two middle bits, retaining their omission
# count t. The exact new type is (a-1+t,S[2:],b) at slack d-2.
# For two retained types a+c>=2, so no passing prefix before bit 2 is
# needed. The right collapse is the reverse-complement operation.
# Whole cliques therefore project to whole cliques, not just separate
# per-layer upper bounds. The left/right projections commute: their
# eligibility and updates depend on disjoint ends and separate counts.
def direct(d,a,x,b,c,y,e):
    return max((x&((1<<j)-1)).bit_count()+(y&((1<<j)-1)).bit_count()-j
               for j in range(d+1)) >= max(a+c,x.bit_count()+y.bit_count()+b+e-d)
rng = np.random.default_rng(100417)
for d in (3,5,7,9,11,13,15,17):
    for _ in range(400):
        a,b,c,e = map(int,rng.integers(0,5,4))
        x,y = map(int,rng.integers(0,1<<d,2))
        if a and c:
            assert direct(d,a,x,b,c,y,e)==direct(
                d-2,a+1-(x&3).bit_count(),x>>2,b,c+1-(y&3).bit_count(),y>>2,e)
        if b and e:
            m = (1<<(d-2))-1
            assert direct(d,a,x,b,c,y,e)==direct(
                d-2,a,x&m,b-1+(x>>(d-2)).bit_count(),c,y&m,e-1+(y>>(d-2)).bit_count())

# Exact cliques at the leaves of the projection hierarchy. Their cardinality
# profiles supply simultaneous demands, including three or more layers.
def small_profiles(d):
    keys = layerkeys(d//2)
    V = [(a,x,b,h) for h,(a,b) in enumerate(keys) for x in range(1<<d)
         if direct(d,a,x,b,a,x,b)]
    G = nx.Graph()
    G.add_nodes_from(range(len(V)))
    for i,(a,x,b,_) in enumerate(V):
        for j,(c,y,e,_) in enumerate(V[:i]):
            if direct(d,a,x,b,c,y,e):
                G.add_edge(i,j)
    ss = set()
    num = 0
    for Q in nx.find_cliques(G):
        v = [0]*len(keys)
        for i in Q:
            v[V[i][3]] += 1
        ss.add(tuple(v))
        num += 1
    ff = []
    for v in sorted(ss,key=sum,reverse=True):
        if not any(all(a<=b for a,b in zip(v,q)) for q in ff):
            ff.append(v)
    print("leaf slack, vertices, maximal cliques, distinct profiles, Pareto profiles:",
          d,len(V),num,len(ss),len(ff),flush=True)
    return np.array(ff,dtype=np.int64)
leaf = {d:small_profiles(d) for d in (1,3,5,7)}

five = [(2,4),(3,3),(4,2),(3,4),(4,3)]
F5 = [[0,0,148,0,0],[0,96,142,0,16],[0,106,138,0,18],[46,126,109,10,18],
      [63,147,71,13,15],[71,147,63,15,13],[109,126,46,18,10],
      [138,106,0,18,0],[142,96,0,16,0],[148,0,0,0,0]]
blocks = [(u,k-u) for k in range(9) for u in range(k+1)]
dom = {}
var = {}
H = []
for u,v in blocks:
    s = 8-u-v
    # Zero tops at the root ONLY; unlike the parent, projections may have tops.
    kk = layerkeys(s if u+v else s-1)
    dom[u,v] = kk
    for a,b in kk:
        var[u,v,a,b] = len(H)
        H.append(prod(2*s+1-2*a-2*b,2*a,2*b))
H[var[0,0,3,3]] = 147
nr = len(dom[0,0])
nv = len(H)
rootkeys = dom[0,0]
rid = {k:i for i,k in enumerate(rootkeys)}
E,cap,kind = [],[],[]
def row(items,r,tag):
    h = [(int(i),int(c)) for i,c in items if c]
    if h and sum(max(0,c)*H[i] for i,c in h)>r:
        E.append(h)
        cap.append(int(r))
        kind.append(tag)

for u,v in blocks:
    s = 8-u-v
    d = 2*s+1
    kk = dom[u,v]
    ids = [var[u,v,a,b] for a,b in kk]
    # Every profile obeys these smaller-slack translated-slice estimates;
    # all product RHSs here come either from the reported solved slacks
    # or the explicit large-q and first-coordinate results in the handoff.
    lens = (0,1,2,3,4,5,6,7,8,10,12,16,25,47,48,84) if not u+v else (0,1,2,3,4,6,8,12,20)
    for i,j in kk:
        for l in lens:
            for t in lens:
                p,q = l+2*i,t+2*j
                sd = d-2*i-2*j
                if sd<17 or min(p,q)<=1 or max(p,q)>=48 or tuple(sorted((p,q))) in ((16,20),(20,25)):
                    bound = prod(sd,p,q)
                else:
                    n = d+l+t
                    bound = kat(n,p)*kat(n,q)//(1<<n)
                row(zip(ids,[C(l,a-i)*C(t,b-j) for a,b in kk]),bound,
                    "root slice" if not u+v else "projected slice")
    if s:
        for (a,b),i in zip(kk,ids):
            if a:
                row([(i,1)]+[(var[u+1,v,k,b],-C(2,t)) for t in range(3)
                              if (k:=a-1+t)+b<=s-1],0,"collapse")
            if b:
                row([(i,1)]+[(var[u,v+1,a,k],-C(2,t)) for t in range(3)
                              if a+(k:=b-1+t)<=s-1],0,"collapse")
    if d in leaf:
        # Nonnegative support functions are exact by the leaf enumeration.
        # Also include directional weights concentrating on disputed counts.
        F = leaf[d]
        W = {tuple(C(p,a)*C(q,b) for a,b in kk)
             for p in (1,2,3,4,6,8,12,20) for q in (1,2,3,4,6,8,12,20)}
        for i in range(len(kk)):
            for j in range(i):
                for f,g in [(1,1),(1,3),(3,1),(1,8),(8,1)]:
                    w = [0]*len(kk)
                    w[i],w[j] = f,g
                    W.add(tuple(w))
        for _ in range(120):
            W.add(tuple(map(int,rng.integers(0,8,len(kk)))))
        for w in W:
            row(zip(ids,w),int((F@w).max()),"leaf joint")
for u,v,bd in [(1,1,1284),(5,4,5787),(4,3,4503),(3,2,3219),(2,1,1935)]:
    for s,t in [(u,v),(v,u)]:
        row([(rid[2,3],s),(rid[3,2],t)],bd,"root joint")
print("hierarchy variables and rows by source:",nv,dict(Counter(kind)),flush=True)

# Floating point selects a nonnegative dual; its upper bound is reconstructed
# by exact integer arithmetic, with positive residuals paid at variable caps.
ri,ci,da = [],[],[]
norm = []
for j,(ent,r) in enumerate(zip(E,cap)):
    n = max([abs(c)*H[i] for i,c in ent]+[r,1])
    norm.append(n)
    for i,c in ent:
        ri.append(j)
        ci.append(i)
        da.append(c*H[i]/n)
M = coo_matrix((da,(ri,ci)),shape=(len(E),nv)).tocsr()
R = np.array(cap,dtype=float)/norm
rootrows = [i for i,t in enumerate(kind) if t.startswith("root")]
def optimize(W,hi,deep=True):
    ids = None if deep else rootrows
    obj = np.array(W,dtype=float)*H
    scaleobj = max(1,float(obj.sum()))
    res = linprog(-obj/scaleobj,A_ub=M if deep else M[ids],
                  b_ub=R if deep else R[ids],
                  bounds=list(zip(np.zeros(nv),np.array(hi)/H)),method="highs")
    if not res.success:
        raise RuntimeError(res.message)
    scale = 1<<54
    delta = [scale*int(w) for w in W]
    bd = 0
    act = Counter()
    for k,f in enumerate(-res.ineqlin.marginals):
        if f<=0:
            continue
        j = k if ids is None else ids[k]
        m = max(0,round(float(f)*scaleobj*scale/norm[j]))
        if m:
            bd += m*cap[j]
            act[kind[j]] += 1
            for i,c in E[j]:
                delta[i] -= m*c
    bd += sum(max(0,z)*int(h) for z,h in zip(delta,hi))
    return bd//scale,act,res.x[:nr]*np.array(H[:nr])

def objective(p,q):
    return [C(p,a)*C(q,b) for a,b in rootkeys]+[0]*(nv-nr)
def caps(p,q,branch=None):
    h = H.copy()
    for i,(a,b) in enumerate(rootkeys):
        if a>p or b>q:
            h[i]=0
    if (p,q)==(4,4):
        h[rid[2,2]],h[rid[3,3]] = 2599,146
    if branch is not None:
        for k,b in zip(five,branch):
            h[rid[k]] = min(h[rid[k]],b)
    return h
B = prod(17,4,4)
W = objective(4,4)
before,_,_ = optimize(W,caps(4,4),False)
after,act,_ = optimize(W,caps(4,4))
bs = [optimize(W,caps(4,4,f))[0] for f in F5]
print("target exact-dual upper: root only, shared projection hierarchy, ten disjunctive bounds, B:",
      before,after,bs,B,"active dual rows",dict(act),flush=True)

# Generate count vectors inside the old five-layer disjunction, then test
# JOINT feasibility. Cap each root count at its demand and maximize their
# sum: a strict integer shortfall certifies impossibility. Shrinking repeats
# this test and never uses an MILP infeasibility status as a certificate.
ra = np.zeros((len(rootrows),nr),dtype=np.int64)
for j,k in enumerate(rootrows):
    for i,c in E[k]:
        ra[j,i] = c
br = np.array([cap[j] for j in rootrows],dtype=float)
# Candidate LP/MILP is only a generator; use strengthened proper rows too.
AA = ra.tolist()
RR = [cap[j] for j in rootrows]
for i in range(5):
    for j in range(5):
        if i+j==0:
            continue
        for u in range(i+1):
            for v in range(j+1):
                AA.append([C(4-i,a-u)*C(4-j,b-v) for a,b in rootkeys])
                RR.append(prod(17-2*u-2*v,4-i+2*u,4-j+2*v))
AAf = np.array(AA,dtype=float)
norm0 = np.maximum(1,np.array(RR,dtype=float))
AAf /= norm0[:,None]
w0 = np.array(W[:nr],dtype=np.int64)
cand = set()
for f in F5:
    if monotonic()>start+210:
        break
    hi = np.array(caps(4,4,f)[:nr])
    for trial in range(2):
        obj = rng.normal(size=nr) if trial else -np.array(
            [w*(1+(a>=1 and b>=1)) for w,(a,b) in zip(w0,rootkeys)],dtype=float)
        rr = milp(obj,integrality=np.ones(nr),bounds=Bounds(np.zeros(nr),hi),
                  constraints=[LinearConstraint(AAf,-np.inf,np.array(RR)/norm0),
                               LinearConstraint(w0,B+1,B+36)],options={"time_limit":1.5})
        if rr.x is None:
            continue
        x = tuple(map(int,np.rint(rr.x)))
        if min(x)<0 or any(y>z for y,z in zip(x,hi)) or not B<int(w0@x)<=B+36:
            continue
        if all(sum(c*n for c,n in zip(r,x))<=b for r,b in zip(AA,RR)):
            cand.add(x)
print("exact integer candidates passing old rows and five-layer disjunction:",len(cand),flush=True)

# For pure transferable conflicts impose NO old outsider assumptions or
# target-specific bounds in the subsolver. The generic hierarchy below
# uses only projected slices, collapse rows, and exact leaf clique bounds.
pureids = [j for j,t in enumerate(kind) if not t.startswith("root")]
MP = M[pureids]
RP = R[pureids]
HH = H.copy()
HH[rid[3,3]] = prod(5,6,6)
# The column normalization in M still uses H, regardless of the actual caps.
def impossible(dem):
    if not dem:
        return False
    h = HH.copy()
    for i in range(nr):
        h[i] = dem.get(i,0)
    W = [int(i in dem) for i in range(nv)]
    scaleobj = sum(dem.values())
    rr = linprog(-np.array(W)*np.array(H)/scaleobj,A_ub=MP,b_ub=RP,
                 bounds=list(zip(np.zeros(nv),np.array(h)/H)),method="highs")
    if not rr.success:
        raise RuntimeError(rr.message)
    if -rr.fun*scaleobj >= scaleobj-1e-6:
        return False
    scale = 1<<50
    delta = [z*scale for z in W]
    total = 0
    for k in np.flatnonzero(rr.ineqlin.marginals<0):
        j = pureids[k]
        y = max(0,round(-float(rr.ineqlin.marginals[k])*scale*scaleobj/norm[j]))
        total += y*cap[j]
        for i,c in E[j]:
            delta[i] -= y*c
    total += sum(max(0,z)*v for z,v in zip(delta,h))
    return total < scale*scaleobj

cores = []
for x in sorted(cand):
    if monotonic()>start+245:
        break
    if any(all(x[i]>=v for i,v in t.items()) for t in cores):
        continue
    dem = {i:v for i,v in enumerate(x) if v}
    if not impossible(dem):
        continue
    for i in sorted(dem,key=lambda i:-x[i]):
        if monotonic()>start+249:
            break
        t = {k:v for k,v in dem.items() if k!=i}
        if impossible(t):
            dem = t
    if len(dem)<=5:
        for i in list(dem):
            l,r = 1,dem[i]
            while l<r and monotonic()<start+252:
                mid = (l+r)//2
                if impossible({**dem,i:mid}):
                    r = mid
                else:
                    l = mid+1
            dem[i] = r
    cores.append(dem)
    print("transferable simultaneous conflict from collapse dual:",[(rootkeys[i],v) for i,v in dem.items()],
          "candidate weight",int(w0@x),flush=True)
print("candidate vectors certified impossible:",sum(any(all(x[i]>=v for i,v in t.items()) for t in cores)
                                                    for x in cand),"of",len(cand),flush=True)
for p,q in [(3,3),(3,4),(4,5),(5,5),(6,7),(8,10),(10,15),(12,12),(15,19),(20,25),(25,30),(38,47)]:
    if monotonic()>start+277:
        break
    w = objective(p,q)
    h = caps(p,q)
    old = optimize(w,h,False)[0]
    new = optimize(w,h)[0]
    b = prod(17,p,q)
    print("transfer conditional on historical slice maxima: p,q,root upper,hierarchy upper,B,cleared:",
          p,q,old,new,b,new<=b,flush=True)
```
