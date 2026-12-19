```python
from math import comb
from time import monotonic
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

start = monotonic()
d = 17
S = np.arange(1 << d, dtype=np.int32)
J = np.arange(d+1, dtype=np.int8)
P = np.zeros((len(S),d+1),dtype=np.int8)
for j in range(d):
    P[:,j+1] = P[:,j]+((S>>j)&1)
rank = P[:,-1].copy()
peak = (2*P-J).max(axis=1)
def members(a,b):
    return S[peak >= np.maximum(2*a,2*rank+2*b-d)]
def meet(xs,a,b,ys,c,e):
    need = np.maximum(a+c,rank[xs,None]+rank[ys]+b+e-d)
    ok = np.zeros(need.shape,dtype=bool)
    for j in range(a+c,d-b-e+1):
        ok |= P[xs,j,None]+P[ys,j]-j >= need
    return ok
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
def rc(x):
    return int(format(((1<<d)-1)^int(x),"017b")[::-1],2)
left = [(1<<min(3,r))-1 | (((1<<max(0,r-3))-1)<<8) for r in range(13)]
Z = left+[rc(z) for z in left]

@lru_cache(None)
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

# Compute the ENTIRE Pareto frontier on several named layers, not just
# positive linear supports. Each winning clique admits one of the 00
# outsider probes. Counts from different probes are never added together.
def frontier_search(keys,seconds):
    deadline = min(monotonic()+seconds,start+187)
    V = [members(*k) for k in keys]
    off = np.cumsum([0]+[len(v) for v in V]).tolist()
    block = [((1<<len(v))-1)<<off[i] for i,v in enumerate(V)]
    U = (1<<off[-1])-1
    h = len(keys)
    adj = []
    for i,((a,b),xs) in enumerate(zip(keys,V)):
        ys = np.concatenate([meet(xs,a,b,v,*k) for k,v in zip(keys,V)],axis=1)
        adj.extend(pack(row) for row in ys)
    assert all((m>>i)&1 for i,m in enumerate(adj))
    classes = {}
    for i,m in enumerate(adj):
        classes[m] = classes.get(m,0)|(1<<i)
    atoms = sorted(classes.items(),key=lambda z:-z[1].bit_count())
    # In a partial clique any compatible true-twin group can be taken whole.
    N = [m for m,g in atoms]
    T = [g for m,g in atoms]
    reps = [(g&-g).bit_length()-1 for g in T]
    AN = [sum(1<<j for j,v in enumerate(reps) if (m>>v)&1) for m in N]
    single = []
    for i,((a,b),xs) in enumerate(zip(keys,V)):
        rows = [((adj[off[i]+j]&block[i])>>off[i]) for j in range(len(xs))]
        cs = {}
        for j,m in enumerate(rows):
            cs[m] = cs.get(m,0)|(1<<j)
        pairs = list(cs.items())
        g = nx.Graph()
        g.add_nodes_from(range(len(pairs)))
        for j,(m,v) in enumerate(pairs):
            for k,(n,q) in enumerate(pairs[:j]):
                if m&q:
                    g.add_edge(j,k)
        single.append([sum(pairs[j][1] for j in q)<<off[i] for q in nx.find_cliques(g)])
    frontier = []
    def dominated(x):
        return any(all(a<=b for a,b in zip(x,y)) for y in frontier)
    def put(x):
        if not dominated(x):
            frontier[:] = [y for y in frontier if not all(a<=b for a,b in zip(y,x))]
            frontier.insert(0,x)
    def counts(m):
        return tuple((m&g).bit_count() for g in block)
    allowed = {}
    for z in Z:
        allowed[z] = pack(np.concatenate([meet(np.array([z]),0,0,v,*k)[0] for v,k in zip(V,keys)]))
    for r in range(9):
        pset = pack(np.concatenate([(P[v,2*r]>=a+r)&(rank[v]-P[v,2*r+1]<=8-r-b)
                                    for v,(a,b) in zip(V,keys)]))
        for az in allowed.values():
            put(counts(pset&az))
    # Symmetric subproblems need only one orientation; insert each reflected
    # attained vector as well. If a later run times out, discard its frontier.
    reflect = [keys.index((b,a)) for a,b in keys]
    nodes = leaves = 0
    @lru_cache(maxsize=30000)
    def ub_layer(i,p):
        return max((p&q).bit_count() for q in single[i]) if p else 0
    def visit(am,raw,chosen):
        nonlocal nodes,leaves
        nodes += 1
        if nodes%128==0 and monotonic()>deadline:
            raise TimeoutError
        x = counts(chosen)
        if not am:
            leaves += 1
            put(x)
            put(tuple(x[i] for i in reflect))
            return
        ub = tuple(x[i]+ub_layer(i,raw&g) for i,g in enumerate(block))
        if dominated(ub):
            return
        pivot = None
        small = len(atoms)+1
        forced = 0
        for i in bits(am):
            bad = am&~AN[i]
            if not bad:
                forced |= 1<<i
            elif (n:=bad.bit_count())<small:
                pivot,small = i,n
        if forced:
            take = raw&sum(T[i] for i in bits(forced))
            visit(am^forced,raw^take,chosen|take)
            return
        # A maximal extension must contain the pivot or one of its nonneighbors.
        branch = (am&~AN[pivot])|(1<<pivot)
        while branch:
            b = branch&-branch
            i = b.bit_length()-1
            branch ^= b
            take = T[i]&raw
            raw ^= take
            am ^= b
            visit(am&AN[i],raw&N[i],chosen|take)
    try:
        for z in reversed(left):
            raw = allowed[z]
            visit(sum(1<<i for i,g in enumerate(T) if g&raw),raw,0)
    except TimeoutError:
        print("INCOMPLETE, not used:",keys,"nodes",nodes,"attained nondominated so far",len(frontier),flush=True)
        return None
    F = np.array(sorted(frontier),dtype=np.int64)
    print("EXACT outsider frontier:",keys,"raw/classes/nodes/leaves/profiles:",
          (off[-1],len(atoms),nodes,leaves,len(F)),"maxima",F.max(axis=0).tolist(),
          "max total",int(F.sum(axis=1).max()),flush=True)
    if len(F)<=32:
        print("all profiles",F.tolist(),flush=True)
    return keys,F

fronts = []
for keys,sec in [
    ([(2,4),(3,3),(4,2)],38),
    ([(2,4),(3,3),(4,2),(3,4),(4,3)],75),
    ([(a,7-a) for a in range(8)],30),
    ([(1,5),(2,4),(3,3),(4,2),(5,1)],40)]:
    if monotonic()>start+180:
        break
    ans = frontier_search(keys,sec)
    if ans is not None:
        fronts.append(ans)

def bc(n,k):
    return comb(n,k) if 0<=k<=n else 0
def master(p,q):
    keys = [(a,b) for a in range(min(p,7)+1) for b in range(min(q,7-a)+1)]
    H = [product(d,2*a,2*b) for a,b in keys]
    H[keys.index((3,3))] = min(H[keys.index((3,3))],147) if (3,3) in keys else 0
    if (p,q)==(4,4):
        H[keys.index((3,3))],H[keys.index((2,2))] = 146,2599
    W = [comb(p,a)*comb(q,b) for a,b in keys]
    B = product(d+p+q,p,q)
    rows,rhs = [],[]
    # Positive u+v uses the smaller-slack optima reported in the handoff.
    # At unchanged slack use only Katona/Harris, not a conjectured RHS.
    for i in sorted(set(range(min(p,4)+1))|{p}):
        for j in sorted(set(range(min(q,4)+1))|{q}):
            if i+j==0:
                continue
            for u in range(min(7,i)+1):
                for v in range(min(7-u,j)+1):
                    n,t,s = d+p+q-i-j,p-i+2*u,q-j+2*v
                    row = [bc(p-i,a-u)*bc(q-j,b-v) for a,b in keys]
                    if not any(row):
                        continue
                    R = product(n,t,s) if u+v or min(t,s)<=1 else K(n,t)*K(n,s)//(1<<n)
                    if R<sum(h*c for h,c in zip(H,row)):
                        rows.append(row)
                        rhs.append(R)
    for u,v,R in [(1,1,1284),(5,4,5787),(4,3,4503),(3,2,3219),(2,1,1935)]:
        for s,t in [(u,v),(v,u)]:
            row = [s if k==(2,3) else t if k==(3,2) else 0 for k in keys]
            rows.append(row)
            rhs.append(R)
    return keys,H,W,B,rows,rhs

def LPbound(p,q,use):
    keys,H,W,B,A,R = master(p,q)
    # Use one convex-combination simplex per projected exact frontier.
    blocks = []
    for key,F in use:
        cols = [(keys.index(k),j) for j,k in enumerate(key) if k in keys]
        if cols:
            blocks.append((cols,F))
    n = len(keys)
    sizes = [len(f) for cols,f in blocks]
    nvar = n+sum(sizes)
    AA = [list(row)+[0]*(nvar-n) for row in A]
    rr = R.copy()
    eq = []
    offset = n
    for cols,F in blocks:
        eq.append([int(offset<=j<offset+len(F)) for j in range(nvar)])
        for k,t in cols:
            row = [0]*nvar
            row[k] = 1
            row[offset:offset+len(F)] = (-F[:,t]).tolist()
            AA.append(row)
            rr.append(0)
        offset += len(F)
    ans = linprog([-v for v in W]+[0]*(nvar-n),A_ub=np.asarray(AA),b_ub=rr,
                  A_eq=np.array(eq) if eq else None,b_eq=[1]*len(eq) if eq else None,
                  bounds=[(0,v) for v in H]+[(0,None)]*(nvar-n),method="highs")
    if not ans.success:
        raise RuntimeError(ans.message)
    # Verify an upper bound without trusting numerical simplex optimality.
    scale = 10**7
    dual = [max(0,round(-float(v)*scale)) for v in ans.ineqlin.marginals]
    residual = [scale*v for v in W]+[0]*(nvar-n)
    bound = sum(y*r for y,r in zip(dual,rr))
    for y,row in zip(dual,AA):
        if y:
            residual = [v-y*c for v,c in zip(residual,row)]
    bound += sum(max(0,v)*h for v,h in zip(residual,H))
    offset = n
    for size in sizes:
        bound += max(residual[offset:offset+size])
        offset += size
    return bound//scale,B

for p,q in [(4,4),(3,3),(3,4),(4,5),(5,5),(6,7),(8,10),(10,15),(12,12),(16,20),(25,30),(38,47)]:
    if monotonic()>start+248:
        break
    old,B = LPbound(p,q,[])
    new,_ = LPbound(p,q,fronts)
    print("transfer p,q: prior master / new exact-dual upper / product:",
          p,q,old,new,B,"branch cleared",new<=B,flush=True)

# Generate integer winners under the valid target master; for any that
# fail a frontier, delete and lower demands to a reusable minimal conflict.
keys,H,W,B,A,R = master(4,4)
A,R,W = np.array(A),np.array(R),np.array(W)
seen = set()
learned = []
rng = np.random.default_rng(81425)
for it in range(36):
    if monotonic()>start+278:
        break
    hi = np.array(H)
    # On a repeated visit respect each learned disjunction by choosing
    # one of its escape bounds, without treating that choice as exhaustive.
    for core in learned:
        j,k = core[int(rng.integers(len(core)))]
        hi[j] = min(hi[j],k-1)
    prefer = np.zeros(len(keys)) if not fronts else np.array(
        [-int(any(k in ks for ks,F in fronts))*int(rng.integers(1,12)) for k in keys])
    ans = milp(prefer,integrality=np.ones(len(keys)),bounds=Bounds(np.zeros(len(keys)),hi),
               constraints=[LinearConstraint(A,-np.inf,R),LinearConstraint(W,B+1,B+36)],
               options={"time_limit":1.0})
    if ans.x is None:
        continue
    x = np.rint(ans.x).astype(np.int64)
    assert np.all(x>=0) and np.all(x<=hi) and np.all(A@x<=R) and B<int(W@x)<=B+36
    if tuple(x) in seen:
        continue
    seen.add(tuple(x))
    for ks,F in fronts:
        cols = [(keys.index(k),j) for j,k in enumerate(ks) if k in keys]
        core = {j:int(x[k]) for k,j in cols if x[k]}
        def impossible(c):
            return not any(all(row[j]>=v for j,v in c.items()) for row in F)
        if not impossible(core):
            continue
        for j in list(core):
            sub = {k:v for k,v in core.items() if k!=j}
            if impossible(sub):
                core = sub
        for j in core:
            lo,hi0 = 1,core[j]
            while lo<hi0:
                mid = (lo+hi0)//2
                if impossible({**core,j:mid}):
                    hi0 = mid
                else:
                    lo = mid+1
            core[j] = lo
        cut = [(keys.index(ks[j]),v) for j,v in core.items()]
        learned.append(cut)
        print("weight",int(W@x),"certified outsider conflict",[(keys[j],v) for j,v in cut],flush=True)
        break
    else:
        if sum(1 for _ in seen)<=5:
            print("frontiers permit candidate, NOT a clique:",int(W@x),x.tolist(),flush=True)
print("distinct target vectors tested / certified rejections:",len(seen),len(learned),flush=True)
```
