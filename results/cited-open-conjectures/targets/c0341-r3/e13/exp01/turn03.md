```python
import itertools, math, time, hashlib
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

start = time.monotonic()
S = 3215660
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
U = [i for i in range(30) if not S>>i&1]
D = [{4} if S>>i&1 else {1,2,3} for i in range(30)]

# Enumerate induced core cycles of length <=7. A chord splits a bad
# odd cycle using complementary chord paths into two odd cycles of
# total length <=16, one of which is again bad.
cycles = []
def visit(path):
    v = path[-1]
    if len(path)>=3 and G.has_edge(v,path[0]):
        if path[1]<v:
            cycles.append([ix[tuple(sorted(e))] for e in
                           zip(path,path[1:]+path[:1])])
        return
    if len(path)<7:
        for w in G[v]:
            if w>path[0] and w not in path and not any(
                    G.has_edge(w,u) for u in path[1:-1]):
                visit(path+[w])
for v in range(12):
    visit([v])
cuts = {}
for C in cycles:
    for f in range(1,1<<len(C)):
        if f.bit_count()%2==0:
            continue
        row,b = [],9*((f.bit_count()-1)//2)
        for j,e in enumerate(C):
            sg = 1 if f>>j&1 else -1
            if e in U:
                row.append((e,sg))
            else:
                b -= 4*sg
        row = tuple(sorted(row))
        cuts[row] = min(cuts.get(row,b),b)
while True:
    old = list(map(frozenset,D))
    for row,b in cuts.items():
        low = sum(min(a*p for p in D[e]) for e,a in row)
        for e,a in row:
            base = low-min(a*p for p in D[e])
            D[e] = {p for p in D[e] if base+a*p<=b}
            assert D[e]
    if old==list(map(frozenset,D)):
        break
dom = {e:np.array(sorted(D[e]),dtype=np.int8) for e in U}
def bc(J,K,x):
    return x.reshape(tuple(len(dom[e]) if e in K else 1 for e in J))
fac = {(e,):np.ones(len(dom[e]),dtype=bool) for e in U}
for r,b in cuts.items():
    if sum(max(a*p for p in D[e]) for e,a in r)<=b:
        continue
    J = tuple(e for e,a in r)
    fac[J] = fac.get(J,True) & (sum(a*bc(J,(e,),dom[e]) for e,a in r)<=b)

# Reverse an exact Boolean variable elimination to materialize ONLY
# extendible prefixes, then all eligible profiles once each.
history = []
left = set(U)
while left:
    def scope(e):
        return tuple(sorted(set().union(*(K for K in fac if e in K))))
    e = min(left,key=lambda e:(math.prod(len(dom[j]) for j in scope(e)),e))
    J = scope(e)
    arr = np.ones(tuple(len(dom[j]) for j in J),dtype=bool)
    for K in list(fac):
        if e in K:
            arr &= bc(J,K,fac.pop(K))
    K = tuple(j for j in J if j!=e)
    tab = arr.transpose([J.index(j) for j in (*K,e)])
    history.append((e,K,tab))
    fac[K] = fac.get(K,True) & tab.any(axis=-1)
    left.remove(e)
P = np.zeros((1,30),dtype=np.uint8)
for e,K,tab in reversed(history):
    opts = tab[tuple(P[:,j] for j in K)] if K else np.broadcast_to(tab,(len(P),len(dom[e])))
    rows,vals = np.nonzero(opts)
    P = P[rows]
    P[:,e] = vals
for e in range(30):
    P[:,e] = dom[e][P[:,e]] if e in U else 4
assert len(P)==1080861
hardness = sum((P[:,e]!=2).astype(np.int8) for e in U if len(D[e])>1)
P = P[np.argsort(-hardness,kind="stable")]
N = len(P)
full = (1<<N)-1
labels = {(e,p):int.from_bytes(np.packbits(P[:,e]==p,bitorder="little").tobytes(),"little")
          for e in U for p in D[e]}
compat = {(e,r):sum(labels[e,p] for p in D[e] if 3-p<=r<=4-p)
          for e in U for r in range(4)}
print("enumerated",N,"seconds",round(time.monotonic()-start,2),flush=True)

# Exact seven-color terminal solver, with optional overlap preferences.
slv = Solver(name="g4")
last = 0
def var():
    global last
    last += 1
    return last
def atmost(xs,k,g=None):
    if k<len(xs):
        for sub in itertools.combinations(xs,k+1):
            slv.add_clause(([] if g is None else [-g])+[-v for v in sub])
def atleast(xs,k,g=None):
    atmost([-v for v in xs],len(xs)-k,g)
X = [[var() for c in range(7)] for v in range(12)]
for vs in X:
    atmost(vs,3)
    atleast(vs,3)
for c,x in enumerate(X[0]):
    slv.add_clause([x if c<3 else -x])
guards = {}
for e,(u,v) in enumerate(E):
    if e not in U:
        for x,y in zip(X[u],X[v]):
            slv.add_clause([-x,-y])
        continue
    ovs = []
    for x,y in zip(X[u],X[v]):
        z = var()
        ovs.append(z)
        for cl in ([-z,x],[-z,y],[-x,-y,z]):
            slv.add_clause(cl)
    for h in (1,2):
        for tag,fn in (("L",atleast),("H",atmost)):
            g = guards[e,tag,h] = var()
            fn(ovs,h,g)

def integral(p):
    required,preferred = [],[]
    for e in U:
        j = int(p[e])
        if j<3:
            required.append(guards[e,"L",3-j])
        if j>1:
            required.append(guards[e,"H",4-j])
        if j==1:
            preferred.append(guards[e,"H",2])
        if j==3:
            preferred.append(guards[e,"L",1])
    slv.conf_budget(180)
    ok = slv.solve_limited(assumptions=required+preferred)
    if not ok and not slv.solve(assumptions=required):
        return None
    model = set(slv.get_model())
    colors = [sum(1<<j for j,x in enumerate(vs) if x in model) for vs in X]
    assert all(c.bit_count()==3 for c in colors)
    rs = [(colors[u]&colors[v]).bit_count() for u,v in E]
    assert all((3-int(p[e])<=rs[e]<=4-int(p[e])) if e in U else rs[e]==0
               for e in range(30))
    return colors,rs

pair = [(1<<u)|(1<<v) for u,v in E]
masks = [m for m in range(4096) if not any(
         m&pair[e]==pair[e] for e in range(30) if e not in U)]
V = np.array([[(m>>v)&1 for m in masks] for v in range(12)])
B = np.array([[int(m&pair[e]==pair[e]) for m in masks] for e in U])
def fractional(p):
    pu = np.array([int(p[e]) for e in U])
    lp = linprog(np.zeros(len(masks)),A_eq=np.vstack((np.ones(len(masks)),V)),
                 b_eq=[7]+[3]*12,A_ub=np.vstack((B,-B)),
                 b_ub=np.r_[4-pu,pu-3],method="highs-ds")
    if not lp.success:
        return None,lp.message
    mass = [(masks[j],Q(float(lp.x[j])).limit_denominator(10**7))
            for j in np.flatnonzero(lp.x>1e-10)]
    assert sum(x for m,x in mass)==7
    assert all(sum(x for m,x in mass if m>>v&1)==3 for v in range(12))
    rs = [sum(x for m,x in mass if m&b==b) for b in pair]
    assert all(3-pu[j]<=rs[e]<=4-pu[j] for j,e in enumerate(U))
    return rs,mass

todo = full
nc = nf = 0
digest = hashlib.sha256()
while todo and time.monotonic()-start<246:
    i = (todo&-todo).bit_length()-1
    p = P[i]
    ans = integral(p)
    if ans is None:
        rs,mass = fractional(p)
        print("unscaled UNSAT","".join(map(str,p)),"fractional",str(mass),flush=True)
        if rs is None:
            break
        nf += 1
        digest.update(repr(mass).encode())
    else:
        colors,rs = ans
        digest.update(bytes(colors))
    # For rational nonintegral overlaps, compute compatibility by exact
    # comparisons rather than rounding to a neighboring integer.
    covered = full
    for e in U:
        r = rs[e]
        q = compat[e,r] if r in (0,1,2,3) else sum(
            labels[e,j] for j in D[e] if 3-j<=r<=4-j)
        covered &= q
    assert (covered>>i)&1
    todo &= ~covered
    nc += 1
    if nc in (1,10,100,1000,3000,10000) or nc%25000==0:
        print("certificates, profiles remaining, seconds",
              nc,todo.bit_count(),round(time.monotonic()-start,2),flush=True)
print("S",S,"exact certified profiles",N-todo.bit_count(),"of",N,
      "certificates",nc,"fractional-only",nf,"digest",digest.hexdigest(),
      "seconds",round(time.monotonic()-start,2))
if not todo:
    print("Exact joint optimum 0: every eligible profile has compatible mask masses;"
          " the zero separator attains 0.")
```
