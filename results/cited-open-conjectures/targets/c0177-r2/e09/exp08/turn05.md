```python
from itertools import product, permutations, combinations
from collections import defaultdict, Counter, deque
from pysat.solvers import Glucose4

R = (1, 1, 2, 3)

def cases():
    for m in (2, 3, 5):
        h = tuple(range(m+1))
        swap = (m,) + h[1:m] + (0,)
        shift = [tuple((t+k)%m for t in range(m))+(m,) for k in range(m)]
        for a in product(range(m), repeat=4):
            if 0 in a and any(a):
                yield "S"+str(m), a, (swap,)+tuple(shift[k] for k in a)
    four = [tuple((t+k)%4 for t in range(4)) for k in range(4)]+[(1,0,2,3)]
    place = [tuple(range(5)), (1,2,3,4,0), (1,0,3,4,2)]
    trans = [tuple((j+1)%5 if t == j else j if t == (j+1)%5 else t
                   for t in range(5)) for j in range(5)]
    for fam, lib, seq in [("F4",four,range(5)), ("P5",place,(0,0,0,1,2)),
                          ("T5",trans,range(5))]:
        for a in sorted(set(permutations(seq))):
            yield fam, a, tuple(lib[k] for k in a)

def conflicts(P):
    n = len(P[0])
    N = 10*n
    g = [set() for _ in range(N)]
    def edge(u,v):
        assert v not in g[u] and u != v
        g[u].add(v)
        g[v].add(u)
    for t in range(2*n):
        for j in range(5):
            edge(5*t+j,5*t+(j+1)%5)
    for j,p in enumerate(P):
        for t,u in enumerate(p):
            edge(5*t+j,5*(n+u)+3*j%5)
    assert all(len(s)==3 for s in g)
    out = set()
    for u in range(N):
        seen,level = {u},{u}
        for d in (1,2,3):
            level = {z for v in level for z in g[v]}-seen
            seen |= level
            for v in level:
                if v>u:
                    out.update((u*N+v)*4+c for c,r in enumerate(R) if d<=r)
    return out

# Compress the positive certificates. Within a fixed vertex labelling, a
# single word works for several placements iff it avoids their union of
# forbidden pairs. A failed union rejects no individual graph.
by_n = defaultdict(list)
for fam,a,P in cases():
    by_n[len(P[0])].append((fam,''.join(map(str,a)),conflicts(P)))

for n,rows in sorted(by_n.items()):
    N = 10*n
    sets = [s for _,_,s in rows]
    core = set.intersection(*sets)
    union = set.union(*sets)
    def x(v,c):
        return 1+4*v+c
    base = []
    for v in range(N):
        base.append([x(v,c) for c in range(4)])
        base.extend([-x(v,c),-x(v,d)] for c,d in combinations(range(4),2))
    pin = {}
    for z in sorted(union):
        h,c = divmod(z,4)
        u,v = divmod(h,N)
        cl = [-x(u,c),-x(v,c)]
        if z not in core:
            pin[z] = 4*N+1+len(pin)
            cl.append(-pin[z])
        base.append(cl)
    def witness(s):
        model = {l for l in s.get_model() if l>0}
        w = tuple(next(c for c in range(4) if x(v,c) in model) for v in range(N))
        bad = {(u*N+v)*4+w[u] for u,v in combinations(range(N),2) if w[u]==w[v]}
        return w,bad
    left = list(range(len(rows)))
    menu = []
    while left:
        active = core.copy()
        bad = None
        with Glucose4(bootstrap_with=base) as s:
            for i in left:
                delta = sets[i]-active
                if bad is None or not bad.isdisjoint(delta):
                    if not s.solve(assumptions=[pin[z] for z in sorted(delta)]):
                        continue
                    w,bad = witness(s)
                for z in sorted(delta):
                    s.add_clause([pin[z]])
                active |= delta
            assert bad is not None and bad.isdisjoint(active)
        covered = [i for i in left if bad.isdisjoint(sets[i])]
        assert left[0] in covered
        left = [i for i in left if not bad.isdisjoint(sets[i])]
        menu.append((w,bad))
        print("MENU",n,len(menu),"new placements",dict(Counter(rows[i][0] for i in covered)),
              "|",' '.join(''.join(map(str,w[j:j+5])) for j in range(0,N,5)),flush=True)
    hist = Counter(sum(bad.isdisjoint(F) for _,bad in menu) for F in sets)
    assert min(hist)>=1
    print("COVER",n,"sheets",len(rows),"labelled graphs;",
          len(menu),"literal witnesses; multiplicities",dict(sorted(hist.items())),flush=True)
```
