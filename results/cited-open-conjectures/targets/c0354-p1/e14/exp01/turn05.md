```python
from math import comb
from time import monotonic
from functools import lru_cache
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

start = monotonic()
d = 17
S = np.arange(1 << d, dtype=np.int32)
P = np.zeros((len(S),d+1),dtype=np.int8)
for j in range(d):
    P[:,j+1] = P[:,j] + ((S >> j) & 1)
rank = P[:,-1].copy()
peak = (2*P-np.arange(d+1,dtype=np.int8)).max(axis=1)
def members(a,b):
    return S[peak >= np.maximum(2*a,2*rank+2*b-d)]
def inside(x,a,b):
    return (P[x,8]>=4+a) & (rank[x]-P[x,9]<=4-b)
def mat(x,a,b,y,c,e):
    need = np.maximum(a+c,rank[x,None]+rank[y]+b+e-d)
    ok = np.zeros(need.shape,dtype=bool)
    for j in range(a+c,d-b-e+1):
        ok |= P[x,j,None]+P[y,j]-j >= need
    return ok
def pack(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
def rc(x):
    return int(format(((1<<17)-1)^int(x),"017b")[::-1],2)
def outsider_probes(a,b):
    # For each rank and each violated product inequality, the leftmost
    # outsider dominates every outsider of that rank violating that inequality.
    left = lambda k,f: ((1<<min(k,f))-1) | (((1<<max(0,k-f))-1)<<8)
    xs = {left(k,a+3) for k in range(min(8,a+3)+10)}
    xs |= {rc(left(k,b+3)) for k in range(min(8,b+3)+10)}
    domain = set(map(int,members(a,b)))
    return sorted(x for x in xs if x in domain and not inside(x,a,b))

def L(m,r):
    return sum(comb(m,i) for i in range(r+1))
def K(m,t):
    if not t:
        return 1<<m
    r,e = divmod(m-t,2)
    return (1<<e)*L(t+2*r,r)
@lru_cache(None)
def product(n,p,q):
    return max(K(m,p)*K(n-m,q) for m in range(p,n-q+1))

# Exact rigidity test in layer 22. Its own pair test uses only j=4..13.
# Group by first-four count, middle nine bits, last-four count; then
# merge equal CLOSED neighborhoods. No external trace uses this quotient.
Y = members(2,2)
code = (((Y>>4)&511)*5+P[Y,4])*5+rank[Y]-P[Y,13]
codes,ix,inv,mult = np.unique(code,return_index=True,return_inverse=True,return_counts=True)
reps = Y[ix]
graph = mat(reps,2,2,reps,2,2)
assert graph.diagonal().all() and np.array_equal(graph,graph.T)
classes = {}
for i,row in enumerate(graph):
    classes.setdefault(pack(row),[]).append(i)
cl = list(classes.values())
pick = [g[0] for g in cl]
adj = [pack(row) for row in graph[np.ix_(pick,pick)]]
wt = [int(mult[g].sum()) for g in cl]
rawclass = np.zeros(len(reps),dtype=np.int32)
for i,g in enumerate(cl):
    rawclass[g] = i
rawclass = rawclass[inv]
U = (1<<len(wt))-1
P22 = Y[inside(Y,2,2)]
assert len(P22)==2738 and sum(wt)==len(Y)
probes = outsider_probes(2,2)
# For the non-product test one orientation suffices by reverse complement.
roots = sorted({int(rawclass[np.searchsorted(Y,min(z,rc(z)))]) for z in probes})
print("22 raw traces, quotient vertices, product count, outside anchor classes:",
      len(Y),len(wt),len(P22),len(roots),flush=True)

# Vertex order for a weighted incompatible-class cover. A color class
# consists of pairwise NONadjacent quotient vertices, hence contributes
# at most one vertex weight. Cover copies may overlap for weighted colors.
order = sorted(range(len(wt)),key=lambda i:(-adj[i].bit_count(),-wt[i],i))
perm = sorted(range(len(wt)),key=lambda i:order[i])
pos = {old:i for i,old in enumerate(order)}
def relabel(m):
    return sum(1<<pos[i] for i in bits(m))
adj = [relabel(adj[i]) for i in order]
wt = [wt[i] for i in order]
roots = [pos[i] for i in roots]
byweight = {}
for i,w in enumerate(wt):
    byweight[w] = byweight.get(w,0) | (1<<i)
def mass(mask):
    return sum(w*(g&mask).bit_count() for w,g in byweight.items())

nodes = 0
stop = start+156
def cover_residue(mask,needed):
    rem = mask
    residual = list(wt)
    while rem:
        cand = rem
        color = []
        while cand:
            b = cand & -cand
            v = b.bit_length()-1
            color.append(v)
            cand &= ~adj[v]
        amount = min(residual[v] for v in color)
        if amount>=needed:
            return rem
        needed -= amount
        for v in color:
            residual[v] -= amount
            if residual[v]==0:
                rem ^= 1<<v
    return 0

def decide(mask,need):
    global nodes
    nodes += 1
    if nodes%64==0 and monotonic()>stop:
        raise TimeoutError
    if need<=0:
        return 0
    if mass(mask)<need:
        return None
    forced = sum(1<<i for i in bits(mask) if mask&~adj[i]==0)
    if forced:
        need -= mass(forced)
        mask ^= forced
        if need<=0:
            return forced
    branch = cover_residue(mask,need)
    # Every clique meeting "need" contains some vertex of "branch".
    while branch:
        z = branch & -branch
        i = z.bit_length()-1
        branch ^= z
        mask ^= z
        ans = decide(mask&adj[i],need-wt[i])
        if ans is not None:
            return forced|ans|z
    return None

def outside_reaches(t):
    for i in roots:
        wi = decide(adj[i]^(1<<i),t-wt[i])
        if wi is not None:
            wi |= 1<<i
            assert mass(wi)>=t and all((wi&~adj[v])==0 for v in bits(wi))
            return mass(wi)
    return None

threshold = None
try:
    # Search for a proved quota; intermediate thresholds remain usable
    # even if a more ambitious decision later times out.
    for t in (2738,2737,2730,2700,2650,2600,2500,2400):
        before = nodes
        yes = outside_reaches(t)
        print("22 demand, outsider-clique witness weight or UNSAT, search nodes:",
              t,yes if yes is not None else "UNSAT",nodes-before,flush=True)
        if yes is not None:
            break
        threshold = t
except TimeoutError:
    print("22 rigidity search timed out; last certified threshold:",threshold,flush=True)

ks = [(a,b) for a in range(5) for b in range(5) if a+b<8]
w = np.array([comb(4,a)*comb(4,b) for a,b in ks],dtype=np.int64)
base = np.array([2*L(8,4-a)*L(8,4-b) for a,b in ks],dtype=np.int64)
H = np.array([product(17,2*a,2*b) for a,b in ks],dtype=np.int64)
B = product(25,4,4)
assert int(w@base)==B-2
I = {k:i for i,k in enumerate(ks)}
H[I[3,3]] = min(H[I[3,3]],146)   # Turn 3 excluded >=147 for a winner.
A,R = [],[]
for i in range(5):
    for j in range(5):
        if i+j==0:
            continue
        for u in range(i+1):
            for v in range(j+1):
                A.append([comb(4-i,a-u)*comb(4-j,b-v) if 0<=a-u<=4-i and 0<=b-v<=4-j else 0
                          for a,b in ks])
                R.append(product(25-i-j,4-i+2*u,4-j+2*v))
A,R = np.array(A,dtype=np.int64),np.array(R,dtype=np.int64)
assert len(A)==224

# Every clique containing an outsider extends to one containing a 00
# outsider probe. For a left deficit in (a,S,b), delete min(a,|S∩[8]|)
# early ones and set a=b=0. For a right excess use reverse complement.
# Deletion of at most a ones loses at most a prefix ones, and the rank
# term drops by the number deleted. Packing left at fixed rank only helps.
outer = [x for x in outsider_probes(0,0) if x<=rc(x)]
D = [P22[mat(np.array([z]),0,0,P22,2,2)[0]] for z in outer]
print("00 outsider reps up to reflection; corresponding product-22 pool sizes:",
      [(z,len(pool)) for z,pool in zip(outer,D)],flush=True)

# Near-product candidates now obey BOTH of the previously discovered
# strict-winner cuts, including the disjunction from layers 23 and 32.
# Product RHSs in the 224 proper rows are ONLY a candidate filter.
def generate(lim22,obj):
    high = H.copy()
    high[I[2,3]] = min(high[I[2,3]],665)  # other side by reflection
    high[I[2,2]] = min(high[I[2,2]],lim22)
    low = np.zeros_like(high)
    rr = milp(obj,integrality=np.ones(len(ks)),bounds=Bounds(low,high),
              constraints=[LinearConstraint(A,-np.inf,R),LinearConstraint(w,B+1,B+36)],
              options={"time_limit":3.0})
    if rr.x is None:
        return None
    x = np.rint(rr.x).astype(np.int64)
    assert np.all(x>=low) and np.all(x<=high) and np.all(A@x<=R) and B<int(w@x)<=B+36
    return x
objects = [np.array([-(20-a-b)*(1 if a==b else 0) for a,b in ks],dtype=float),
           np.array([abs(a-b)-2*(a==b) for a,b in ks],dtype=float)]
# Also generate exact near-product vectors by placing the deficit in a single layer.
cand = {}
for t in sorted({2738,2737,2700,threshold or 2738}):
    for obj in objects:
        x = generate(t,obj)
        if x is not None:
            cand[tuple(x.tolist())] = x
    for h in (125,146):
        for lim in (600,665):
            for k in ks:
                if k in ((3,3),(2,2),(2,3),(3,2),(3,4),(4,3)):
                    continue
                x = base.copy()
                x[I[3,3]],x[I[2,2]],x[I[2,3]],x[I[3,2]]=h,t,lim,lim
                x[I[3,4]],x[I[4,3]]=0,0
                i = I[k]
                x[i] += (B+1-int(w@x)+int(w[i])-1)//int(w[i])
                if np.all(x<=H) and np.all(A@x<=R):
                    assert int(w@x)>B
                    cand[tuple(x.tolist())] = x
print("distinct exact candidate vectors after earlier cuts:",len(cand),flush=True)

if threshold is not None:
    # Two-layer certificates independent of p,q: if Y22 has at least t
    # members then they lie in P22. Each member y of layer ab must pass
    # at least t members of P22. Evaluate by representative counts.
    # Grouping is valid only on the witness interval for this pair.
    floors = sorted({threshold,2738}|{int(x[I[2,2]]) for x in cand.values()
                                     if int(x[I[2,2]])>=threshold})
    caps = {t:[] for t in floors}
    branchcaps = {t:np.zeros((2*len(outer),len(ks)),dtype=np.int64) for t in floors}
    # Include BOTH orientations; a fixed parameter is symmetric but a
    # candidate need not have symmetric layer counts.
    zs = sorted(set(outer)|{rc(z) for z in outer})
    for t in floors:
        branchcaps[t] = np.zeros((len(zs),len(ks)),dtype=np.int64)
    zm = mat(np.array(zs,dtype=np.int32),0,0,P22,2,2)
    for l,(a,b) in enumerate(ks):
        ys = members(a,b)
        f,g = a+2,b+2
        code = (((ys>>f)&((1<<(d-f-g))-1))*18+P[ys,f])*18+(rank[ys]-P[ys,d-g])
        _,ii,back,n = np.unique(code,return_index=True,return_inverse=True,return_counts=True)
        cap_counts = np.zeros(len(ii),dtype=np.int32)
        pool_counts = np.zeros((len(zs),len(ii)),dtype=np.int32)
        for i in range(0,len(ii),128):
            sub = ii[i:i+128]
            ok = mat(ys[sub],a,b,P22,2,2)
            cap_counts[i:i+len(sub)] = ok.sum(axis=1)
            for k,m in enumerate(zm):
                pool_counts[k,i:i+len(sub)] = ok[:,m].sum(axis=1)
        z_ok = mat(np.array(zs,dtype=np.int32),0,0,ys,a,b)
        for t in floors:
            caps[t].append(int(n[cap_counts>=t].sum()))
            for k in range(len(zs)):
                branchcaps[t][k,l] = np.count_nonzero(z_ok[k] & (pool_counts[k,back]>=t))
                if (a,b)==(2,2):
                    branchcaps[t][k,l] = min(branchcaps[t][k,l],int(zm[k].sum()))
    status = Counter()
    examples = {}
    for x in cand.values():
        t = int(x[I[2,2]])
        if t<threshold:
            status["below 22 rigidity threshold"] += 1
            continue
        excess = np.flatnonzero(x>caps[t])
        if len(excess):
            k = int(excess[0])
            tag = "two-layer conflict"
            example = (t,ks[k],int(x[k]),caps[t][k],int(w@x))
        elif not np.any((branchcaps[t]>=x).all(axis=1)):
            tag = "no common outsider branch"
            example = (t,int(w@x),x.tolist())
        else:
            tag = "unresolved"
            example = (t,int(w@x),x.tolist())
        status[tag] += 1
        examples.setdefault(tag,example)
    print("candidate classification and examples:",dict(status),examples,flush=True)
    for t in floors:
        active = branchcaps[t][:,I[2,2]]>=t
        if not active.any():
            print("C22 >=",t,"precludes every outsider",flush=True)
            continue
        ub = int((np.minimum(branchcaps[t][active],H)@w).max())
        print("C22 quota, viable outsider branches, winner-weight upper using smaller-slack caps,"
              " number of layers whose outsider-free pair cap is <= product layer count:",
              t,int(active.sum()),ub,int(np.count_nonzero(np.array(caps[t])<=base)),flush=True)
elif cand:
    x = min(cand.values(),key=lambda x:int(np.abs(x-base).sum()))
    print("unresolved candidate nearest product in count L1, weight and rows:",int(w@x),
          [[int(x[I[a,b]]) if (a,b) in I else 0 for b in range(5)] for a in range(5)],flush=True)
```
