```python
from collections import Counter, defaultdict
from itertools import combinations, product
from pysat.solvers import Solver

def edge(u, v):
    return tuple(sorted((u, v)))

def incid(F):
    I = defaultdict(list)
    for f in F:
        for e in combinations(sorted(f), 2):
            I[e].append(f)
    return I

def adj(E):
    N = defaultdict(set)
    for v, w in E:
        N[v].add(w)
        N[w].add(v)
    return N

def ok(N, c, v):
    return len({c[w] for w in N[v]}) >= min(3, len(N[v]))

def component(v, N):
    seen, todo = {v}, [v]
    while todo:
        for w in N[todo.pop()]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen

def sphere_coloring(F):
    I = incid(F)
    N = adj(I)
    assert all(len(fs) == 2 for fs in I.values())
    assert len(N)-len(I)+len(F) == 2 and len(component(next(iter(N)), N)) == len(N)
    for v in N:
        link = adj([tuple(w for w in f if w != v) for f in F if v in f])
        assert all(len(ws) == 2 for ws in link.values())
        assert component(next(iter(link)), link) == N[v]
    with Solver(name="g3") as sol:
        def lit(v, a):
            return 4*v+a+1
        for v in N:
            sol.add_clause([lit(v,a) for a in range(4)])
            for a,b in combinations(range(4),2):
                sol.add_clause([-lit(v,a),-lit(v,b)])
            for T in combinations(range(4),min(3,len(N[v]))-1):
                sol.add_clause([lit(w,a) for w in N[v] for a in range(4) if a not in T])
        assert sol.solve()
        model = set(sol.get_model())
        c = {v:next(a for a in range(4) if lit(v,a) in model) for v in N}
    assert all(ok(N,c,v) for v in N)
    return c

def guard(tri, z):
    return {tuple(sorted((a,b,z))) for a,b in combinations(tri,2)}

def normalize(c, p, q, x, target=2):
    colors = [c[p],c[q],c[x]]
    assert len(set(colors)) == 3
    colors.extend(set(range(4))-set(colors))
    perm = dict(zip(colors,[0,1,target,5-target]))
    return {v:perm[a] for v,a in c.items()}

def capped_disk(F, p, x, q, y, n):
    I = incid(F)
    bd = {e for e,fs in I.items() if len(fs)==1}
    assert bd == {edge(p,x),edge(x,q),edge(q,y),edge(y,p)}
    pq = edge(p,q)
    if pq not in I:
        # Draw pq on the outside; guard both resulting triangular faces.
        c = sphere_coloring(F | guard((p,x,q),n) | guard((p,y,q),n+1))
        c = normalize(c,p,q,x)
        case = "outer diagonal"
    else:
        # The existing chord splits the disk. Guard each half from outside.
        D = {f:set() for f in F}
        for e, fs in I.items():
            if e != pq and len(fs)==2:
                f,g = fs
                D[f].add(g)
                D[g].add(f)
        fx = next(f for f in F if x in f)
        A = component(fx,D)
        B = F-A
        assert B and not any(y in f for f in A) and not any(x in f for f in B)
        c = normalize(sphere_coloring(A | guard((p,x,q),n)),p,q,x)
        d = normalize(sphere_coloring(B | guard((p,y,q),n+1)),p,q,y,3)
        assert all(c[v]==d[v] for v in c.keys() & d.keys())
        c.update(d)
        case = "split at existing chord"
    c = {v:c[v] for v in range(n)}
    N = adj(I)
    assert (c[p],c[x],c[q]) == (0,2,1) and c[y] in (2,3)
    assert all(ok(N,c,v) for v in N if v not in (p,x,q,y))
    E = set(I) | {edge(h,z) for h in (p,q) for z in (n,n+1)} | {(x,n),(y,n+1)}
    final = adj(E)
    k = 0
    for a,b in product(range(4),repeat=2):
        c[n], c[n+1] = a,b
        k += all(ok(final,c,v) for v in final)
    assert k >= (3 if c[y]==2 else 4)
    return case,k

counts, closings = Counter(), Counter()
F = set(combinations(range(4),3))
for n in range(4,16):
    if n > 4:
        tri = (n-4,n-3,n-2)
        F.remove(tri)
        F |= guard(tri,n-1)
    for (u,v), (f,g) in incid(F).items():
        s, = set(f)-{u,v}
        t, = set(g)-{u,v}
        disk = F-{f,g}
        for R in ((u,s,v,t),(s,u,t,v)):
            kind,k = capped_disk(disk,*R,n)
            counts[kind] += 1
            closings[kind,k] += 1
print("boundary forcing by triangulated caps:", sorted(counts.items()))
print("outside-tip pairs closing the SAT-chosen interior witness:", sorted(closings.items()))

# Larger matching seeds with dual cuts instead of fillings:
# independent sectors on p=0,q=1,s=2,t=3, with any subset of five edges.
# For sectors that do not connect p to q, request arbitrary colors other
# than the incident pole color on every tip adjacent to a pole.
E = [(0,2),(0,3),(1,2),(1,3),(2,3)]
cases, requests = Counter(), Counter()
for mask in range(32):
    N = {v:set() for v in range(4)}
    for i,(v,w) in enumerate(E):
        if mask >> i & 1:
            N[v].add(w)
            N[w].add(v)
    connected = 1 in component(0,N)
    cases[connected] += 1
    assert all(ok(N,(0,1,2,3),v) for v in (2,3))
    if connected:
        continue
    incident = sorted(N[0] | N[1])
    for cs in product(range(4),repeat=len(incident)):
        fixed = dict(zip(incident,cs))
        if any(fixed[v]==h for h in (0,1) for v in N[h]):
            continue
        requests[len(incident)] += 1
        assert any(all(c[v]==fixed[v] for v in fixed) and all(ok(N,c,v) for v in (2,3))
                   for c in ((0,1,a,b) for a,b in product(range(4),repeat=2)))
print("five-edge masks by pole connectivity:", sorted(cases.items()),
      "independent incident-tip requests checked:", sorted(requests.items()))

# At most one pole-connecting sector may remain if every original gap
# has been merged into the outer face. Else two sector paths form a cycle
# separating two original gaps. Use 2,3 on the special sector. All other
# sectors supply their freely requested colors independently to each pole.
demands = 0
for h in (0,1):
    for k in range(3):
        for initial in combinations((2,3),k):
            for d in range(4):  # extra degree capped at 3
                demands += 1
                assert any(len(set(initial)|set(cs)) >= min(3,k+d)
                           for cs in product(set(range(4))-{h},repeat=d))
print("one connecting sector plus arbitrary cut sectors: pole completion profiles", demands)
```
