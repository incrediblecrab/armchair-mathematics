```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time, itertools, collections, math
from fractions import Fraction
import numpy as np
import networkx as nx
from pysat.solvers import Solver
from scipy.optimize import linprog

# Finish the complementary k=2 slice (0 through 11 unit edges).
# Generate canonical skeletons in batches by appending their least significant bit.
t0 = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
ALL = (1<<30)-1
def bits(x):
    while x:
        y = x & -x
        yield y.bit_length()-1
        x -= y

cycles = {j:set() for j in (3,4,5)}
def walk(s,path,mask):
    v = path[-1]
    for w in G[v]:
        e = 1 << ix[tuple(sorted((v,w)))]
        if w == s and len(path) >= 3:
            cycles[len(path)].add(mask|e)
        elif w > s and w not in path and len(path) < 5:
            walk(s,path+[w],mask|e)
for s in G:
    walk(s,[s],0)
tri,quad,pent = (sorted(cycles[j]) for j in (3,4,5))
auto = sorted({tuple(ix[tuple(sorted((f[u],f[v])))] for u,v in E)
               for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()})
assert len(auto)==120
sub = np.arange(1024)
tables = np.zeros((120,3,1024),dtype=np.uint32)
for i,f in enumerate(auto):
    for j in range(30):
        tables[i,j//10] |= (((sub>>(j%10))&1) << f[j]).astype(np.uint32)
byedge = [[c for c in tri+pent if c>>e&1] for e in range(30)]

def children(parents):
    out = []
    for e in range(30):
        # If H is the largest integer in its orbit, deleting its lowest 1
        # leaves an orbit maximum: any lex improvement of that prefix would
        # already improve H before reaching the appended bit.
        bit = 1<<e
        x = parents[(parents & (2*bit-1))==0] | bit
        for c in byedge[e]:
            x = x[(x&c)!=c]
        if len(x)==0:
            continue
        for a,b,c in tables[1:]:
            p = a[x&1023] | b[(x>>10)&1023] | c[x>>20]
            x = x[x>=p]
        out.append(x)
    return np.concatenate(out) if out else np.array([],dtype=np.uint32)
assert auto[0]==tuple(range(30))

colors = [sum(1<<j for j in c) for c in itertools.combinations(range(5),2)]
def cv(i,c): return 1+10*i+c
def sel(t,e): return 121+30*t+e
base = [[cv(0,0)]]
for v in range(12):
    base.append([cv(v,c) for c in range(10)])
    base.extend([-cv(v,c),-cv(v,d)] for c,d in itertools.combinations(range(10),2))
for e,(u,v) in enumerate(E):
    for i,x in enumerate(colors):
        for j,y in enumerate(colors):
            for t,ok in enumerate((not(x&y),bool(x&y),x!=y)):
                if not ok:
                    base.append([-sel(t,e),-cv(u,i),-cv(v,j)])
S = Solver(name="g4",bootstrap_with=base)
stats = collections.Counter()
def image_masks(H):
    return [int(a[H&1023] | b[(H>>10)&1023] | c[H>>20]) for a,b,c in tables]
def initial_masks(h):
    A = h ^ ALL
    B = A.copy()
    for c in tri:
        for i in bits(c):
            z = 1<<i
            B[(h&(c^z))==(c^z)] &= np.uint32(ALL^z)
    for c in quad:
        for i in bits(c):
            z = 1<<i
            A[(h&(c^z))==(c^z)] &= np.uint32(ALL^z)
    return A,B

# Integer lookup tables keep the skeleton loop inexpensive.
def set_list(offset):
    return [[[offset+10*j+i for i in bits(m)] for m in range(1024)] for j in range(3)]
look = [set_list(121+30*t) for t in range(3)]
def ids(t,x):
    a,b,c = look[t]
    return a[x&1023]+b[(x>>10)&1023]+c[x>>20]

M = ((np.arange(4096)[None,:] >> np.arange(12)[:,None]) & 1).astype(int)
O = np.stack([M[u]*M[v] for u,v in E])
def rat(xs):
    fs = [Fraction(float(x)).limit_denominator(10**7) for x in xs]
    d = math.lcm(*(f.denominator for f in fs))
    return np.array([f.numerator*(d//f.denominator) for f in fs],dtype=object),d
def exact_leaf(H,A,B):
    L = np.array([1 if (H>>e)&1 else 2 if (A>>e)&1 else 3 if (B>>e)&1
                  else 5 for e in range(30)],dtype=int)
    assert all(sum(L[e] for e in bits(c)) not in (3,5) for c in tri+quad+pent)
    allowed = np.flatnonzero(~np.any(O[L==1],axis=0))
    n = len(allowed)
    p = L%2
    eq = np.column_stack((np.vstack((np.ones(n,dtype=int),M[:,allowed])),[-2]+[-1]*12))
    ub = np.column_stack(((2*p[:,None]-1)*O[:,allowed],1-p))
    rhs = L//2
    beq = np.array([1]+[0]*12)
    cost = np.array([0]*n+[-1])
    r = linprog(cost,A_ub=ub,b_ub=rhs,A_eq=eq,b_eq=beq,
                bounds=(0,None),method="highs-ds")
    assert r.success,r.message
    idx = np.flatnonzero(r.x>1e-10)
    x,d = rat(r.x[idx])
    y,h = rat(np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    z,w = y[:13],y[13:]
    assert idx[-1]==n and min(x)>=0 and max(w)<=0
    assert np.all(eq[:,idx]@x == beq.astype(object)*d)
    assert np.all(ub[:,idx]@x <= rhs.astype(object)*d)
    assert np.all(z@eq+w@ub <= cost.astype(object)*h)
    b = Fraction(int(x[-1]),d)
    assert Fraction(int(z[0]+w@rhs),h) == -b
    stats["fractional_leaves"] += 1
    if stats["fractional_leaves"] <= 2 or b<2:
        print("integral obstruction; exact b, L, primal, dual",b,L.tolist(),d,
              [(int(allowed[i]),int(j)) for i,j in zip(idx[:-1],x[:-1])],
              h,list(map(int,y)),flush=True)
    if b<2:
        D = nx.Graph()
        for e,(u,v) in enumerate(E):
            for q in (0,1):
                D.add_edge((u,q),(v,q^int(p[e])),weight=int(L[e]))
        og = min(nx.shortest_path_length(D,(v,0),(v,1),weight="weight") for v in G)
        print("COUNTEREXAMPLE k=2, odd girth",og,"chi",2+1/b,flush=True)
        raise SystemExit

def cover(H,A,B):
    stats["calls"] += 1
    if S.solve(assumptions=ids(0,H)+ids(1,A)+ids(2,B)):
        # Exactly check the five integral masses, independent of auxiliaries.
        model = S.get_model()[:120]
        X = [colors[i%10] for i,z in enumerate(model) if z>0]
        assert len(X)==12
        dis = neq = 0
        for e,(u,v) in enumerate(E):
            a,b = X[u],X[v]
            if not (a&b): dis |= 1<<e
            if a!=b: neq |= 1<<e
        assert (H & ~dis)==(A & dis)==(B & ~neq)==0
        stats["verified"] += 1
        return
    core = set(S.get_core())
    conflicts = [c & ~H for c in tri if (c&H).bit_count()==1 and (c&~H)&~A==0]
    if conflicts:
        m = max(conflicts,key=lambda m:sum(sel(1,e) in core for e in bits(m)))
        a,b = bits(m)
        cover(H,A^(1<<a),B)
        cover(H,A^(1<<b),B)
    elif A&B:
        e = max(bits(A&B),key=lambda j:(sel(1,j) in core)+(sel(2,j) in core))
        cover(H,A^(1<<e),B)
        cover(H,A,B^(1<<e))
    else:
        exact_leaf(H,A,B)

parents = np.array([0],dtype=np.uint32)
for m in range(12):
    if m: parents = children(parents)
    aa,bb = initial_masks(parents)
    # Burnside stabilizer cross-check and number of labeled skeletons.
    stab = np.zeros(len(parents),dtype=np.int16)
    for a,b,c in tables:
        stab += (a[parents&1023] | b[(parents>>10)&1023] | c[parents>>20])==parents
    assert np.all(120%stab==0)
    labeled = int((120//stab).sum())
    tested = 0
    for H,A,B in zip(parents.tolist(),aa.tolist(),bb.tolist()):
        cover(H,A,B)
        tested += 1
        if tested%2048==0 and time.monotonic()-t0>258: break
    print("unit edges",m,"orbits tested/of",tested,len(parents),"labeled total",labeled,
          "cumulative",dict(stats),"seconds",round(time.monotonic()-t0,1),flush=True)
    if tested!=len(parents): break
S.delete()
```
