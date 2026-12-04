```python
from collections import Counter, defaultdict
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

deadline = monotonic() + 255

# The 24 spherical faces of Figure 1, including its outer face.
F14 = [
    (0,1,2),(0,1,7),(0,7,6),(0,6,5),(0,5,4),(0,4,3),(0,3,2),
    (1,7,9),(1,9,8),(1,8,2),(2,3,11),(2,11,10),(2,10,8),
    (3,4,11),(5,6,12),(5,4,12),(9,7,13),(9,13,8),
    (4,11,12),(11,12,10),(10,8,13),(10,13,6),(10,6,12),(13,6,7)
]

def edge(u, v):
    return tuple(sorted((u, v)))

def incidences(faces):
    d = defaultdict(list)
    for f in faces:
        for u, v in combinations(f, 2):
            d[edge(u, v)].append(f)
    return d

I14 = incidences(F14)
G14 = nx.Graph(list(I14))
assert len(I14) == 36 and all(len(q) == 2 for q in I14.values())
assert sorted(v for v, d in G14.degree() if d == 4) == [3,5,9]

# Names are (one-based copy number, paper vertex subscript).
removed = {(1,0),(2,1),(3,0)}
alias = {(2,0):(1,1), (3,2):(1,1), (2,2):(1,2), (3,1):(2,7)}
names = sorted({alias.get((i,j),(i,j)) for i in (1,2,3) for j in range(14)
                if (i,j) not in removed})
assert len(names) == 35
F, eligible = [], set()
for i, avoid in [(1,3),(2,9),(3,3)]:
    for f in F14:
        if any((i,j) in removed for j in f):
            continue
        t = tuple(sorted(names.index(alias.get((i,j),(i,j))) for j in f))
        F.append(t)
        if avoid not in f:
            eligible.add(t)
I = incidences(F)
rim = nx.Graph([e for e, q in I.items() if len(q) == 1])
p = [min(rim)]
last = None
while True:
    nxt = min(w for w in rim[p[-1]] if w != last)
    if nxt == p[0]:
        break
    last = p[-1]
    p.append(nxt)
rimedges = [edge(v,p[(j+1) % len(p)]) for j,v in enumerate(p)]
assert len(p) == len(set(p)) == len(rim)
choices = [j for j,e in enumerate(rimedges) if I[e][0] in eligible]

def certify_disk(faces, walk):
    inc = incidences(faces)
    boundary = {edge(walk[j-1],w) for j,w in enumerate(walk)}
    assert len(set(walk)) == len(walk) == len(boundary)
    assert all(len(q) in (1,2) for q in inc.values())
    assert {e for e,q in inc.items() if len(q) == 1} == boundary
    g = nx.Graph(list(inc))
    assert nx.is_connected(g) and len(g)-len(inc)+len(faces) == 1
    links = defaultdict(nx.Graph)
    for f in faces:
        for v in f:
            links[v].add_edge(*(w for w in f if w != v))
    for v,h in links.items():
        assert nx.is_connected(h)
        ds = sorted(dict(h.degree()).values())
        assert ds == ([1,1]+[2]*(len(h)-2) if v in walk else [2]*len(h))
    return g

certify_disk(F,p)
print("core vertices, bounded faces, eligible faces:",len(names),len(F),len(eligible))
print("core vertex order:",names)
print("outer cycle:",p,"eligible cut indices:",choices,flush=True)

class Budget(Exception):
    pass

def checktime():
    if monotonic() >= deadline:
        raise Budget

def test(D):
    cut = set(D)
    broken = [I[rimedges[j]][0] for j in D]
    assert len(set(broken)) == len(D)
    opt = sorted(eligible-set(broken))
    nf = len(opt)
    faces = [f for f in F if f not in broken]
    walk, tips = [], {}
    for j,u in enumerate(p):
        walk.append(u)
        if j not in cut:
            continue
        v = p[(j+1) % len(p)]
        f = I[rimedges[j]][0]
        w, = set(f)-{u,v}
        t = len(names)+len(tips)
        tips[j] = t
        walk.append(t)
        faces.extend([(u,t,w),(v,t,w)])
    g = certify_disk(faces,walk)
    n = len(g)
    A = [set(g[v]) for v in range(n)]
    for j,t in tips.items():
        u,v = rimedges[j]
        assert v not in A[u] and A[t] == set(I[rimedges[j]][0])
    incopt = [[j for j,f in enumerate(opt) if v in f] for v in range(n)]
    colors = range(4)
    def x(v,c):
        return 4*v+c+1
    # Inner features: R[j] = require intact face j rainbow;
    # Q[v] = require the actual neighborhood, including shared broken tips, to pass.
    R = [4*n+1+j for j in range(nf)]
    Q = [4*n+nf+1+v for v in range(n)]
    features = set(R+Q)
    # Master variables: M[j] = mark j; U[v] = no optional mark incident with v.
    M = [j+1 for j in range(nf)]
    U = [nf+1+v for v in range(n)]
    nw = 0
    sample = None
    with Solver(name='m22') as s, Solver(name='m22') as master:
        for v in range(n):
            s.add_clause([x(v,c) for c in colors])
            for c,d in combinations(colors,2):
                s.add_clause([-x(v,c),-x(v,d)])
            for small in combinations(colors,min(3,len(A[v]))-1):
                s.add_clause([-Q[v]]+[x(w,c) for w in sorted(A[v])
                                       for c in colors if c not in small])
            for j in incopt[v]:
                master.add_clause([-U[v],-M[j]])
            master.add_clause([U[v]]+[M[j] for j in incopt[v]])
        for f,gate in [(f,[-r]) for f,r in zip(opt,R)]+[(f,[]) for f in broken]:
            for u,v in combinations(f,2):
                for c in colors:
                    s.add_clause(gate+[-x(u,c),-x(v,c)])
        # Only a mandatory triangle's *corners* are normalized. Its tip is free.
        for c,v in enumerate(broken[0]):
            s.add_clause([x(v,c)])
        master.set_phases(M)
        while master.solve():
            checktime()
            mm = {a for a in master.get_model() if a > 0}
            sel = [j for j,m in enumerate(M) if m in mm]
            hard = {R[j] for j in sel} | {Q[v] for v in range(n) if U[v] in mm}
            active = features.copy()
            while not s.solve(assumptions=sorted(active)):
                checktime()
                relax = set(s.get_core() or ())-hard
                if not relax:
                    print("REJECTION: cut indices",D,"outer walk",walk,
                          "mandatory faces",broken,"optional marked faces",
                          [opt[j] for j in sel],flush=True)
                    return None
                # Prefer relaxing a core-neighborhood demand that many possible
                # intact marks could repair. This affects speed, not feasibility.
                a = max(relax,key=lambda z:(len(incopt[z-Q[0]]) if z >= Q[0] else 0,-z))
                active.remove(a)
            model = {a for a in s.get_model() if a > 0}
            col = [next(c for c in colors if x(v,c) in model) for v in range(n)]
            bad = [j for j,f in enumerate(opt) if len({col[v] for v in f}) != 3]
            deficient = [v for v in range(n)
                         if len({col[w] for w in A[v]}) < min(3,len(A[v]))]
            # Independently expand the particular requested marking and check
            # every vertex directly, using open neighborhoods and actual degrees.
            adj = [a.copy() for a in A]
            extended = col.copy()
            for j in sel:
                f = opt[j]
                missing, = set(colors)-{col[v] for v in f}
                t = len(adj)
                adj.append(set(f))
                extended.append(missing)
                for v in f:
                    adj[v].add(t)
            assert all(len({extended[w] for w in a}) >= min(3,len(a)) for a in adj)
            nw += 1
            if sample is None:
                sample = (walk, ''.join(map(str,col)),len(sel),len(bad),len(deficient))
            # Exclude precisely the masks this witness certifies: every selected
            # intact face is rainbow and every deficient vertex touches a mark.
            master.add_clause([M[j] for j in bad]+[U[v] for v in deficient])
        return nw, 1 << nf, sample

jobs = []
for k in range(1,len(choices)+1):
    for D in combinations(choices,k):
        if len({I[rimedges[j]][0] for j in D}) != k:
            continue
        contiguous = sum((j-1) % len(p) not in D for j in D) <= 1
        jobs.append((not contiguous,k,D))
jobs.sort()
stats = defaultdict(Counter)
print("planned cut sets:",Counter("other" if other else "consecutive" for other,k,D in jobs),
      flush=True)
try:
    for pos,(other,k,D) in enumerate(jobs):
        checktime()
        out = test(D)
        if out is None:
            break
        nw,nm,sample = out
        key = ("other" if other else "consecutive",k)
        st = stats[key]
        st.update(cuts=1,markings=nm,witnesses=nw,single_witness=int(nw==1))
        st["max_witnesses"] = max(st["max_witnesses"],nw)
        if pos == 0:
            print("first cut",D,"sample (walk, core+broken-tip colors, number of intact marks,"
                  " nonrainbow faces, deficient vertices):",sample,flush=True)
        if pos+1 == len(jobs) or jobs[pos+1][:2] != (other,k):
            print(key,dict(st),flush=True)
except Budget:
    print("BUDGET; current cut not counted:",D,flush=True)
print("completed cut sets and marked graphs:",
      sum(s["cuts"] for s in stats.values()),sum(s["markings"] for s in stats.values()),
      flush=True)
```
