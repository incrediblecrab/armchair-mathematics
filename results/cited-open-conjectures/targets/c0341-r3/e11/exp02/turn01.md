```python
import itertools, math, pickle, tempfile, time
from collections import Counter
from fractions import Fraction

import networkx as nx
import numpy as np
from scipy.optimize import linprog

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
seeds = ["432434111134112233132212414344", "123421144244123221424442324443"]
full = (1 << 30) - 1
pent = sum(1 << i for i in (3,27,24,26,4))
U = np.arange(4096, dtype=np.int64)
V = ((U[None,:] >> np.arange(12)[:,None]) & 1).astype(np.int8)
D = np.array([V[u]*(1-V[v]) for u,v in E], dtype=np.int8)
J = np.array([V[u]*V[v] for u,v in E], dtype=np.int8)
H = np.vstack([np.ones(4096, dtype=np.int8), V])
cuts = np.array([sum(int(V[u,m] != V[v,m]) << i for i,(u,v) in enumerate(E))
                 for m in range(0,4096,2)], dtype=np.uint32)
assert len(set(cuts)) == 2048

faces = [s for s in itertools.combinations(range(12),3)
         if all(G.has_edge(u,v) for u,v in itertools.combinations(s,2))]
dual = nx.Graph()
for a,b in itertools.combinations(range(len(faces)),2):
    edge = tuple(sorted(set(faces[a]) & set(faces[b])))
    if len(edge) == 2:
        dual.add_edge(a,b,idx=ei[edge])
reps = []
for a,b in itertools.combinations(range(len(faces)),2):
    path = nx.shortest_path(dual,a,b)
    if len(path) >= 4:
        reps.append(sum(1 << dual[u][v]["idx"] for u,v in zip(path,path[1:])))
pool = np.concatenate([cuts ^ rep for rep in reps])
assert len(np.unique(pool)) == len(pool)
print("dual face pairs by path length:", dict(Counter(r.bit_count() for r in reps)),
      "distinct noncuts per seed:", len(pool), flush=True)

def old_clauses(p):
    clauses = set()
    for root in G:
        def dfs(u, second, seen, length, even, odd):
            for v in G[u]:
                if v < root or (v != root and seen >> v & 1):
                    continue
                i = ei[tuple(sorted((u,v)))]
                for n,ev,od in ((2*p[i], even | (1<<i), odd),
                                (9-2*p[i], even, odd | (1<<i))):
                    length2 = length+n
                    if length2 > 9:
                        continue
                    if v == root:
                        if second >= 0 and second < u and length2 % 2:
                            assert length2 == 9
                            clauses.add((ev,od))
                    elif length2 < 9:
                        dfs(v, v if second == -1 else second, seen | (1<<v),
                            length2, ev, od)
        dfs(root,-1,1<<root,0,0,0)
    return sorted(clauses)

def law(q,k,objective):
    # Enumerate all masks; delete only columns forced to have zero mass.
    active = np.ones(4096,dtype=bool)
    for i in np.flatnonzero(q == k+1):
        active &= J[i] == 0
    idx = np.flatnonzero(active)
    d = D[:,idx].astype(float)
    sol = linprog(np.einsum("i,ij->j",objective,d),
                  A_ub=np.vstack([d,-d]), b_ub=np.r_[q,1-q],
                  A_eq=H[:,idx], b_eq=[2*k+1]+[k]*12,
                  bounds=(0,None),method="highs-ds")
    if not sol.success:
        return None, ("LP status",sol.status)
    pos = np.flatnonzero(sol.x > 1e-9)
    mass = [Fraction(float(sol.x[j])).limit_denominator(10**7) for j in pos]
    den = math.lcm(*(x.denominator for x in mass))
    nums = [int(x*den) for x in mass]
    masks = idx[pos].tolist()
    def exact(row):
        return sum(n for n,m in zip(nums,masks) if row[m])
    ds = [exact(row) for row in D]
    if not (all(n>0 for n in nums) and sum(nums)==(2*k+1)*den
            and all(exact(row)==k*den for row in V)
            and all((int(q[i])-1)*den <= t <= int(q[i])*den for i,t in enumerate(ds))):
        return None, ("rational reconstruction failed",)
    return (den,list(zip(masks,nums)),ds), None

def reduce_filter(xs, d0, d1):
    # For X=1 at a d<p edge, C must be 1; for X=0 at a d>p-1 edge, C must be 0.
    tabs = []
    for j in range(6):
        part = (cuts >> (5*j)) & 31
        a,b = (d0>>(5*j))&31, (d1>>(5*j))&31
        tab = []
        for x in range(32):
            required = x&a
            ok = (part & (required | ((31^x)&b))) == required
            tab.append(int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little"))
        tabs.append(tab)
    t0,t1,t2,t3,t4,t5 = tabs
    return np.fromiter((not (t0[x&31] & t1[(x>>5)&31] & t2[(x>>10)&31] &
                             t3[(x>>15)&31] & t4[(x>>20)&31] & t5[(x>>25)&31])
                        for x in xs.tolist()),dtype=bool,count=len(xs))

rng = np.random.default_rng(41193)
data = {}
for seed in seeds:
    p = np.array(list(map(int,seed)),dtype=int)
    clauses = old_clauses(p.tolist())
    xs = pool.copy()
    for ev,od in clauses:
        xs = xs[((xs & ev) != 0) | ((xs & od) != od)]
    eligible = xs.copy()
    print("seed",seed,"old mixed-branch/core 9-cycles",len(clauses),
          "eligible",len(xs),flush=True)
    laws3, laws4, flags = [], [], []
    for j in range(12):
        if not len(xs):
            break
        cert,err = law(p,3,rng.uniform(-1,1,30))
        if err:
            print("seed-law issue",err,flush=True)
            continue
        den,ms,ds = cert
        d0 = sum(1<<i for i,t in enumerate(ds) if t < int(p[i])*den)
        d1 = sum(1<<i for i,t in enumerate(ds) if t > (int(p[i])-1)*den)
        if any((d0,d1)==x[:2] for x in laws3):
            continue
        xs = xs[reduce_filter(xs,d0,d1)]
        laws3.append((d0,d1,cert))
    postcut = len(xs)
    print("certified seed/cut reductions",len(eligible)-postcut,"remaining",postcut,flush=True)
    deadline = time.monotonic()+82
    while len(xs) and time.monotonic()<deadline:
        X = int(xs[rng.integers(len(xs))])
        bits = np.array([(X>>i)&1 for i in range(30)])
        cert,err = law(p+bits,4,(2*bits-1)*rng.uniform(.8,1.2,30))
        if err:
            flags.append((X,err))
            xs = xs[xs!=X]
            if len(flags)<=3:
                print("needs exact follow-up",X,err,flush=True)
            continue
        den,ms,ds = cert
        zero = sum(1<<i for i,t in enumerate(ds) if t < int(p[i])*den)
        one = sum(1<<i for i,t in enumerate(ds) if t > int(p[i])*den)
        good = ((xs & zero)==0) & ((xs & one)==one)
        assert np.any(good) and (X & zero)==0 and (X & one)==one
        laws4.append((zero,one,cert))
        xs = xs[~good]
    print("directly covered",postcut-len(xs)-len(flags),"unpriced",len(xs),
          "flags",len(flags),"exact target certificates by fixed-edge count",
          dict(Counter((z|o).bit_count() for z,o,_ in laws4)),flush=True)
    data[seed] = dict(clauses=clauses,eligible=eligible,remaining=xs,
                      laws3=laws3,laws4=laws4,flags=flags)
with tempfile.NamedTemporaryFile(prefix="ico4_exact_",suffix=".pkl",dir=".",delete=False) as f:
    pickle.dump(data,f)
    print("artifact",f.name,flush=True)
```
