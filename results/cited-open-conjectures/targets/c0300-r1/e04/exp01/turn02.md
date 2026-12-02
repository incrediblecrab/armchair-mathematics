```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from random import Random
from time import monotonic

import networkx as nx
from pysat.solvers import Solver

start = monotonic()
rng = Random(831903)
sharp = {(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(1,5),(2,6),(6,7),(3,7)}
sharp_alpha = max(len(S) for h in range(9) for S in combinations(range(8), h)
                  if not any(a in S and b in S for a,b in sharp))
assert sharp_alpha == 3

def edge(u,v):
    return (min(u,v), max(u,v))

def boundary(f):
    return [edge(x,y) for x,y in zip(f, f[1:]+f[:1])]

def make_patch(tag, h):
    if tag == "sharp":
        face = (4,8,9,10,11,5)
        E = set(sharp) | set(boundary(face))
        protected = sharp
        outer = (8,9,10,11)
        n = 12
    else:
        n = int(tag)
        face = tuple(range(n))
        E = set(boundary(face))
        protected = set()
        outer = tuple(sorted(rng.sample(face,4)))
    faces = [face]
    for _ in range(h):
        choices = []
        for j,f in enumerate(faces):
            eligible = [e for e in boundary(f) if e not in protected]
            choices += [(j,e,g) for e,g in combinations(eligible,2) if not set(e)&set(g)]
        if not choices:
            return
        j,e,g = rng.choice(choices)
        for i,f in enumerate(faces):
            new = []
            for u,v in zip(f,f[1:]+f[:1]):
                new.append(u)
                ed = edge(u,v)
                if ed==e:
                    new.append(n)
                elif ed==g:
                    new.append(n+1)
            faces[i] = tuple(new)
        f = faces.pop(j)
        i = f.index(n)
        f = f[i:] + f[:i]
        i = f.index(n+1)
        faces.extend((f[:i+1],f[i:]+f[:1]))
        E.difference_update((e,g))
        for v in e:
            E.add(edge(v,n))
        for v in g:
            E.add(edge(v,n+1))
        E.add((n,n+1))
        n += 2
    return n,tuple(sorted(E)),outer

def adjacency(n,E):
    adj = [0]*n
    for u,v in E:
        adj[u] |= 1<<v
        adj[v] |= 1<<u
    return adj

def independent_number(adj):
    @lru_cache(None)
    def f(mask):
        if not mask:
            return 0
        b = mask & -mask
        rest = mask ^ b
        return max(f(rest), 1+f(rest & ~adj[b.bit_length()-1]))
    return f((1<<len(adj))-1)

# Keep only presentations where a coloring that repeats one patch is
# impossible: the graph formed by closing ONE patch contains a triangle.
pool = defaultdict(list)
seen = set()
for rep in range(3600):
    tag = rng.choice(("sharp","sharp","4","5","6","7","8"))
    h = rng.randrange(1,8)
    item = make_patch(tag,h)
    if not item:
        continue
    n,E,(a,b,c,d) = item
    adj = adjacency(n,E)
    for p in ((a,b,d,c),(b,c,a,d)):
        key = (n,E,p)
        if key in seen:
            continue
        seen.add(key)
        tris = sum((adj[l]&adj[r]).bit_count() for l,r in zip(p[:2],p[2:]))
        if not tris:
            continue
        al = independent_number(adj)
        pool[tag,h].append((Fraction(al,n),-tris,rng.random(),n,E,p))
for items in pool.values():
    items.sort()
print("one-copy-triangular presentations generated:", sum(map(len,pool.values())),
      "by seed:", {tag:sum(len(v) for (s,h),v in pool.items() if s==tag)
                   for tag in sorted({s for s,h in pool})}, flush=True)

def ring_edges(n,E,p,k):
    return tuple([(i*n+u,i*n+v) for i in range(k) for u,v in E]
                 + [(i*n+r,((i+1)%k)*n+l) for i in range(k)
                    for l,r in zip(p[:2],p[2:])])

positive = tuple(combinations(range(8),6))
negative = tuple(combinations(range(8),4))

def rooted_law(n,E,p,k,t,budget):
    # Color c is one equiprobable independent-set row. Fix the two
    # right-port triples on the LAST copy, identically for k=2 and k=3.
    m = n*k
    edges = ring_edges(n,E,p,k)
    def var(v,c):
        return 8*v+c+1
    units = []
    for r,cs in zip(p[2:],(set(range(3)),set(range(t)) | set(range(3,6-t)))):
        v = (k-1)*n+r
        units.extend(var(v,c) if c in cs else -var(v,c) for c in range(8))
    with Solver(name="g4") as s:
        for v in range(m):
            base = 8*v+1
            for cs in positive:
                s.add_clause([base+c for c in cs])
            for cs in negative:
                s.add_clause([-base-c for c in cs])
        for u,v in edges:
            for c in range(8):
                s.add_clause([-var(u,c),-var(v,c)])
        s.conf_budget(budget)
        result = s.solve_limited(assumptions=units)
        if result is not True:
            return result
        model = {lit for lit in s.get_model() if lit>0}
    colors = [sum(1<<c for c in range(8) if var(v,c) in model) for v in range(m)]
    assert all(x.bit_count()==3 for x in colors)
    assert all(not colors[u]&colors[v] for u,v in edges)
    assert colors[(k-1)*n+p[2]] == 7
    assert colors[(k-1)*n+p[3]] == sum(1<<c for c in set(range(t))|set(range(3,6-t)))
    return tuple(tuple(colors[i*n:(i+1)*n]) for i in range(k))

def common_law(n,E,p,budget):
    adj = adjacency(n,E)
    r,s = p[2:]
    ts = (0,) if (adj[r]>>s)&1 else (1,2,3) if adj[r]&adj[s] else (1,2,0,3)
    status = []
    for t in ts:
        two = rooted_law(n,E,p,2,t,budget)
        if not isinstance(two,tuple):
            status.append((t,2,str(two)))
            continue
        three = rooted_law(n,E,p,3,t,budget)
        if not isinstance(three,tuple):
            status.append((t,3,str(three)))
            continue
        # Every k>=2 is a sum of 2s and 3s. At each concatenation,
        # the previous right masks coincide with the expected seam.
        for k in (3,5,7,9,11):
            blocks = three + two*((k-3)//2)
            colors = sum(blocks,())
            assert all(not colors[u]&colors[v] for u,v in ring_edges(n,E,p,k))
        return t,two,three
    return None,status,None

def verify_class(n,E,p):
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(E)
    assert nx.is_connected(G) and nx.is_biconnected(G)
    assert max(dict(G.degree()).values()) <= 3 and all(G.degree(v)==2 for v in p)
    assert not any(nx.triangles(G).values())
    T = G.copy()
    rim = (p[0],p[1],p[3],p[2])
    for i,v in enumerate(rim):
        T.add_edges_from(((v,n+i),(n+i,n+(i+1)%4),(n+i,n+4)))
    assert nx.check_planarity(T)[0]
    for k in (2,3):
        ed = ring_edges(n,E,p,k)
        H = nx.Graph(ed)
        assert len(H)==k*n and H.number_of_edges()==len(ed)
        assert not nx.number_of_selfloops(H) and not any(nx.triangles(H).values())
        assert max(dict(H.degree()).values())<=3 and nx.check_planarity(H)[0]

done = Counter()
ts = Counter()
sizes = Counter()
unresolved = []
bestsharp = None
hardest = None
tested = 0
# Round-robin across seed and depth, lowest alpha/n first in each bucket.
for rank in range(40):
    for (tag,h),items in sorted(pool.items()):
        if rank>=len(items) or monotonic()-start>235:
            continue
        ratio,negtris,_,n,E,p = items[rank]
        verify_class(n,E,p)
        t,two,three = common_law(n,E,p,2400)
        tested += 1
        if t is None:
            unresolved.append((tag,h,str(ratio),n,E,p,two))
            continue
        done[tag] += 1
        sizes[n] += 1
        ts[t] += 1
        if tag=="sharp":
            assert sharp <= set(E) and min(p)>=8
            # The core has alpha=3; ports can all be empty. Thus the
            # closed-walk maximum for unit core weights is exactly 3k.
            score = (negtris,n)
            if bestsharp is None or score<bestsharp[0]:
                bestsharp = (score,dict(n=n,edges=E,ports=p,t=t,
                                       alpha_over_n=str(ratio),two=two,three=three))
        score = (ratio,negtris,-n)
        if hardest is None or score<hardest[0]:
            hardest = (score,dict(tag=tag,n=n,edges=E,ports=p,t=t,
                                  alpha_over_n=str(ratio)))
    if monotonic()-start>235:
        break
print("tested",tested,"all-period certificates by seed",dict(done),
      "seam intersections /8",dict(ts),"orders",dict(sorted(sizes.items())))
print("lowest tested certified patch ratio:",hardest)
print("exact all-period sharp example (vertex color-bitmasks):",bestsharp)
print("unresolved (not violations):",len(unresolved))
for x in unresolved[:5]:
    print(x)
```
