```python
from collections import Counter, defaultdict
from itertools import combinations
from pysat.solvers import Solver

# Seek a compact certificate: the same core colors AND the same nine potential
# broken-tip colors for every cut set, without requiring any tip's missing color.
F14 = [
    (0,1,2),(0,1,7),(0,7,6),(0,6,5),(0,5,4),(0,4,3),(0,3,2),
    (1,7,9),(1,9,8),(1,8,2),(2,3,11),(2,11,10),(2,10,8),
    (3,4,11),(5,6,12),(5,4,12),(9,7,13),(9,13,8),
    (4,11,12),(11,12,10),(10,8,13),(10,13,6),(10,6,12),(13,6,7)
]
removed = {(1,0),(2,1),(3,0)}
alias = {(2,0):(1,1),(3,2):(1,1),(2,2):(1,2),(3,1):(2,7)}
def rep(i,j):
    return alias.get((i,j),(i,j))
names = sorted({rep(i,j) for i in (1,2,3) for j in range(14)
                if (i,j) not in removed})
idx = {v:k for k,v in enumerate(names)}
faces, eligible = [], set()
for i, avoid in [(1,3),(2,9),(3,3)]:
    for f in F14:
        if any((i,j) in removed for j in f):
            continue
        t = tuple(sorted(idx[rep(i,j)] for j in f))
        faces.append(t)
        if avoid not in f:
            eligible.add(t)
inc = defaultdict(list)
for f in faces:
    for e in combinations(f,2):
        inc[e].append(f)
p = [0,6,5,4,3,2,1,18,19,17,28,27,26,25,24]
def edge(u,v):
    return tuple(sorted((u,v)))
rim = [edge(v,p[(j+1)%len(p)]) for j,v in enumerate(p)]
assert set(rim) == {e for e,ff in inc.items() if len(ff)==1}
indices = [j for j,e in enumerate(rim) if inc[e][0] in eligible]
cut = [rim[j] for j in indices]
broken = [inc[e][0] for e in cut]
n, k = len(names), len(cut)
assert (n,len(faces),len(eligible),k,len(set(broken))) == (35,53,47,9,9)
A0 = [set() for _ in names]
for u,v in inc:
    A0[u].add(v)
    A0[v].add(u)

def build(d):
    A = [a.copy() for a in A0] + [set() for _ in cut]
    for i,((u,v),f) in enumerate(zip(cut,broken)):
        if d >> i & 1:
            A[u].remove(v)
            A[v].remove(u)
            A[n+i].update(f)
            for w in f:
                A[w].add(n+i)
    return A

graphs = [build(d) for d in range(1<<k)]
def x(v,c):
    return 4*v+c+1
def check(c,d):
    return all(len({c[w] for w in a}) >= min(len(a),3) for a in graphs[d])

colors = range(4)
with Solver(name="m22") as s:
    for v in range(n+k):
        s.add_clause([x(v,c) for c in colors])
        for a,b in combinations(colors,2):
            s.add_clause([-x(v,a),-x(v,b)])
    for f in sorted(eligible):
        for u,v in combinations(f,2):
            for c in colors:
                s.add_clause([-x(u,c),-x(v,c)])
    for c,v in enumerate(broken[0]):
        s.add_clause([x(v,c)])
    # Share a gate whenever two different cuts give precisely the same local
    # neighborhood. Absent tips have no demand and are simply ignored.
    gates, bycut = {}, []
    for A in graphs:
        req = set()
        for v,a in enumerate(A):
            if not a:
                continue
            key = tuple(sorted(a))
            if key not in gates:
                z = 4*(n+k)+1+len(gates)
                gates[key] = z
                for small in combinations(colors,min(3,len(a))-1):
                    s.add_clause([-z]+[x(w,c) for w in key for c in colors if c not in small])
            req.add(gates[key])
        bycut.append(req)
    todo, templates = set(range(1,1<<k)), []
    def cover(ds):
        ds = sorted(set(ds) & todo)
        if not ds:
            return
        req = sorted(set.union(*(bycut[d] for d in ds)))
        if not s.solve(assumptions=req):
            assert len(ds)>1, ("no universal-for-markings coloring for cut",ds[0])
            m = len(ds)//2
            cover(ds[:m])
            cover(ds[m:])
            return
        model = {a for a in s.get_model() if a>0}
        c = [next(b for b in colors if x(v,b) in model) for v in range(n+k)]
        assert all(len({c[v] for v in f})==3 for f in eligible)
        covered = {d for d in range(1,1<<k) if check(c,d)}
        assert set(ds) <= covered
        todo.difference_update(covered)
        templates.append((c,covered))
    cover(todo)
    assert not todo
print("templates:",len(templates),"distinct local gates:",len(gates))
for j,(c,ds) in enumerate(templates):
    if j >= 16:
        break
    print("template",j,"cuts covered",len(ds),"also covers empty cut",check(c,0))
    print("copy rows, v0 through v13 (- means deleted):",
          [''.join('-' if (i,v) in removed else str(c[idx[rep(i,v)]])
                   for v in range(14)) for i in (1,2,3)])
    print("tip colors in eligible rim order:",''.join(map(str,c[n:])),
          "rim indices:",indices)
    print("broken-tip colors not their triangles' missing colors:",
          [indices[i] for i,f in enumerate(broken) if c[n+i] in {c[v] for v in f}])
    print("minimum seen at present vertices by cut size:",
          {h:min(len({c[w] for w in a}) for d in ds if d.bit_count()==h
                 for a in graphs[d] if a) for h in sorted({d.bit_count() for d in ds})})
print("named cut/mark choices certified:",
      sum(1<<(len(eligible)-d.bit_count()) for d in range(1,1<<k)))
```
