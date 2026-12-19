```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import time, math, random, collections
from fractions import Fraction as F
import numpy as np
import networkx as nx
from scipy.optimize import linprog

start = time.monotonic()
rng = random.Random(731924)
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
u,v = np.array(E).T
aut = np.array([[ei[tuple(sorted((f[a],f[b])))] for a,b in E]
                for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
anti = [next(b for b,d in nx.single_source_shortest_path_length(G,a).items() if d == 3)
        for a in range(12)]
dist = nx.single_source_shortest_path_length(G,0)
layers = [tuple(sorted((dist[a],dist[b]))) for a,b in E]

cycles = []
def dfs(s,path,used):
    a = path[-1]
    for b in G[a]:
        if b == s and len(path) >= 3 and path[1] < a:
            cycles.append([ei[tuple(sorted(e))] for e in zip(path,path[1:]+[s])])
        elif b > s and not (used >> b & 1):
            dfs(s,path+[b],used | (1 << b))
for s in range(12):
    dfs(s,[s],1 << s)
C = np.zeros((len(cycles),30),dtype=np.int16)
for i,c in enumerate(cycles):
    C[i,c] = 1
at = [np.flatnonzero(C[:,e]) for e in range(30)]
M = ((np.arange(4096)[None,:] >> np.arange(12)[:,None]) & 1).astype(np.int8)
O = M[u]*M[v]
A = np.vstack((np.ones(4096,dtype=np.int8),M))
ab = np.array([-2]+[-1]*12,dtype=np.int8)
ks = [2,3,4,5,7,10,16,31,64]

def make_profile(t,k):
    g = 2*k+3
    kind = (t//len(ks)) % 6
    if kind == 0:
        p = [rng.randrange(2) for _ in E]
    elif kind == 1:
        p = [1]*30
        for j in rng.sample(range(30),rng.randint(1,5)):
            a,b = E[j]
            p[j] = p[ei[tuple(sorted((anti[a],anti[b])))]] = 0
    elif kind == 2:
        layerbits = {x:rng.randrange(2) for x in sorted(set(layers))}
        p = [layerbits[x] for x in layers]
        for j in rng.sample(range(30),rng.randrange(5)):
            p[j] ^= 1
    elif kind == 3:
        p = [1]*30
    elif kind == 4:
        p = [0]*30
        for j in rng.sample(range(30),rng.randint(1,7)):
            p[j] = 1
    else:
        p = [rng.randrange(2) for _ in E]
        for i,(a,b) in enumerate(E):
            j = ei[tuple(sorted((anti[a],anti[b])))]
            p[max(i,j)] = p[min(i,j)]
    if rng.randrange(4) != 0:
        switch = [rng.randrange(2) for _ in range(12)]
        p = [p[i]^switch[a]^switch[b] for i,(a,b) in enumerate(E)]
    p = np.array(p,dtype=np.int16)
    odd = (C@p)%2 != 0
    if not odd.any():
        return
    lo = 2-p
    L = 2*k+p
    slack = C@L-g
    relevant = [a[odd[a]] for a in at]
    order = list(range(30))
    style = rng.randrange(4)
    if style == 0:
        floors = [lo]
    elif style == 1:
        r = (g+2)//3
        floors = [r+((p-r)%2),lo]
    elif style == 2:
        mid = np.array([rng.randint(1,max(2,g*2//3)) for _ in E])
        floors = [mid+((p-mid)%2),lo]
    else:
        j = rng.randrange(30)
        a,b = E[j]
        picked = {a,b} | (set(G[a]) & set(G[b]))
        mid = np.array([1 if x in picked and y in picked else rng.randint(2,max(2,g//2))
                        for x,y in E])
        floors = [mid+((p-mid)%2),lo]
    for floor in floors:
        rng.shuffle(order)
        for e in order:
            a = relevant[e]
            delta = int(L[e]-floor[e])
            if len(a):
                delta = min(delta,int(slack[a].min()))
            if delta > 0:
                assert delta%2 == 0
                L[e] -= delta
                slack[at[e]] -= delta
    assert np.all(L >= lo) and np.all(L <= 2*k+p)
    assert np.all(slack[odd] >= 0)
    assert all(L[e] == lo[e] or (len(a) and slack[a].min() == 0)
               for e,a in enumerate(relevant))
    sums = C@L
    return L,p,int(sums.min()),int(sums[odd].min())

def rational_vector(xs):
    fs = [F(float(x)).limit_denominator(10**6) for x in xs]
    d = math.lcm(*(f.denominator for f in fs))
    nums = [f.numerator*(d//f.denominator) for f in fs]
    dtype = np.int64 if max([d]+list(map(abs,nums))) < 2**45 else object
    return np.array(nums,dtype=dtype),d

def exact_opt(L,p):
    # Unit paths forbid both endpoints in a mask, so omitted masses are exactly zero.
    allowed = np.flatnonzero(~np.any(O[L==1],axis=0))
    n = len(allowed)
    eq = np.column_stack((A[:,allowed],ab))
    ub = np.column_stack(((2*p[:,None]-1)*O[:,allowed],1-p))
    rhs = L//2
    c = np.zeros(n+1,dtype=np.int8)
    c[-1] = -1
    beq = np.array([1]+[0]*12,dtype=np.int8)
    # Normalize palette surplus to one: total mass 2*b+1, each marginal b.
    r = linprog(c,A_ub=ub,b_ub=rhs,A_eq=eq,b_eq=beq,
                bounds=(0,None),method="highs-ds")
    if not r.success:
        return None,r.message
    idx = np.flatnonzero(r.x > 1e-10)
    if n not in idx:
        return None,"absent b"
    x,d = rational_vector(r.x[idx])
    y,h = rational_vector(np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    z,w = y[:13],y[13:]
    b = F(int(x[-1]),d)
    if not (np.all(x>=0) and np.array_equal(eq[:,idx]@x,beq.astype(object)*d)
            and np.all(ub[:,idx]@x <= rhs.astype(object)*d)
            and np.all(w<=0) and np.all(z@eq+w@ub <= c.astype(object)*h)
            and F(int(z[0]+w@rhs),h) == -b):
        return None,"rational reconstruction not certified"
    masses = [(int(allowed[i]),int(j)) for i,j in zip(idx[:-1],x[:-1]) if j]
    return b,dict(mass_den=d,mass_nums=masses,dual_den=h,dual_nums=list(map(int,y)))

print("edge order",E,"core cycles",len(cycles),"automorphisms",len(aut),flush=True)
seen = set()
stats = collections.defaultdict(collections.Counter)
best = {}
best_interacting = None
fail = collections.Counter()
t = 0
while t < 1800 and time.monotonic()-start < 215:
    k = ks[t%len(ks)]
    obj = make_profile(t,k)
    t += 1
    if obj is None:
        continue
    L,p,girth,og = obj
    if girth >= 2*k+3:
        continue
    key = k,min(map(bytes,L.astype(np.uint8)[aut]))
    if key in seen:
        continue
    seen.add(key)
    b,cert = exact_opt(L,p)
    if b is None:
        fail[cert] += 1
        continue
    gap = b-k
    cycle_bound = F(og-1,2)
    assert b <= cycle_bound
    stats[k]["certified"] += 1
    stats[k]["stronger_than_odd_cycle"] += int(b < cycle_bound)
    stats[k]["at_threshold"] += int(gap == 0)
    if k not in best or gap < best[k][0]:
        best[k] = (gap,girth,og,L.tolist(),b)
    if b < cycle_bound and (best_interacting is None or gap < best_interacting[0]):
        best_interacting = (gap,k,girth,og,L.tolist(),b,cert)
    if gap < 0:
        print("COUNTEREXAMPLE",k,girth,og,L.tolist(),"b",b,"chi",2+1/b,cert,flush=True)
        break
print("generated",t,"distinct eligible outside ordinary-girth theorem",len(seen),
      "uncertified",dict(fail))
for k in sorted(best):
    print("k",k,dict(stats[k]),"min(b-k),girth,oddg,L,b:",best[k])
print("closest certified departure from odd-cycle optimum:",best_interacting)
```
