```python
from itertools import product, combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# Test a uniform positive certificate for the guarded ladders. Work first
# on the triangulated disk BEFORE inserting any stellation centers.
# Flip an outermost rung iff both incident outer cells are bare.
# In two rings also flip H--P_0; in three rings the hub faces are guarded.
# Each selected edge should give a rainbow neighbor triple to BOTH ends.
alphabet = "rlSsEeOo"

def edge(u, v):
    return (u,v) if u < v else (v,u)

def tri_edges(t):
    return [edge(x,y) for x,y in combinations(t,2)]

def check(words):
    n = len(words[0])
    layers = len(words)+1
    rings = [list(range(1+k*n,1+(k+1)*n)) for k in range(layers)]
    H = 0
    size = 1+n*layers
    faces = []
    guards = []
    for i in range(n):
        faces.append(((H,rings[0][i],rings[0][(i+1)%n]), layers==3))
    for k,w in enumerate(words):
        for i,g in enumerate(w):
            j = (i+1)%n
            p,a = rings[k][i],rings[k+1][i]
            q,b = rings[k][j],rings[k+1][j]
            x,y,h,t = (a,q,p,b) if g=="r" or g.isupper() else (p,b,a,q)
            guarded = g not in "rl"
            length = {"s":1,"e":2,"o":3}.get(g.lower(),1)
            path = [x]+list(range(size,size+length-1))+[y]
            size += length-1
            if guarded:
                guards.append((k,i,h,t))
            for u,v in zip(path,path[1:]):
                faces.extend([((h,u,v),guarded),((t,u,v),guarded)])

    flips = {edge(rings[-2][i],rings[-1][i]) for i in range(n)
             if words[-1][i-1] in "rl" and words[-1][i] in "rl"}
    if layers==2:
        flips.add(edge(H,rings[0][0]))
    opposites = {e:[] for e in flips}
    original = set()
    marked = []
    for t,guarded in faces:
        assert len(set(t))==3
        es = set(tri_edges(t))
        original.update(es)
        selected = es & flips
        assert len(selected)<=1 and not (selected and guarded)
        if selected:
            e, = selected
            opposites[e].append(next(v for v in t if v not in e))
        if guarded:
            marked.append(t)

    auxiliary = original-flips
    for e,op in opposites.items():
        assert len(op)==2 and op[0]!=op[1]
        auxiliary.add(edge(*op))
    assert nx.check_planarity(nx.Graph(list(auxiliary)))[0]

    covered = set()
    for (u,v),(x,y) in opposites.items():
        for center,neighbors in ((u,(v,x,y)),(v,(u,x,y))):
            assert all(edge(center,z) in original for z in neighbors)
            assert all(e in auxiliary for e in tri_edges(neighbors))
            covered.add(center)
    for t in marked:
        assert all(e in auxiliary for e in tri_edges(t))
        covered.update(t)
    assert covered==set(range(size))

    # Obtain an actual witness, then check the paper's condition on the
    # ORIGINAL graph (including every stellation center, excluding flip edges).
    var = lambda v,c: 1+4*v+c
    clauses = [[var(H,0)]]
    for v in range(size):
        clauses.append([var(v,c) for c in range(4)])
        clauses.extend([[-var(v,c),-var(v,d)] for c,d in combinations(range(4),2)])
    for u,v in auxiliary:
        clauses.extend([[-var(u,c),-var(v,c)] for c in range(4)])
    with Solver(name="g3",bootstrap_with=clauses) as s:
        assert s.solve()
        model = set(s.get_model())
    color = [next(c for c in range(4) if var(v,c) in model) for v in range(size)]
    for t in marked:
        seen = {color[z] for z in t}
        assert len(seen)==3
        v = len(color)
        color.append(next(iter(set(range(4))-seen)))
        original.update(edge(v,z) for z in t)
    nbr = [set() for _ in color]
    for u,v in original:
        nbr[u].add(v)
        nbr[v].add(u)
    diversity = [len({color[u] for u in ns}) for ns in nbr]
    assert all(x>=min(3,len(ns)) for x,ns in zip(diversity,nbr))
    return (len(color),len(flips),[tuple(color[v] for v in ring) for ring in rings],
            [(k,i) for k,i,h,t in guards if color[h]==color[t]],dict(Counter(diversity)))

# Exhaust all choices on BOTH sides of rung 0 in EVERY annulus, including
# instances with no bare junction. Fill remote cells with alternating bare
# diagonals. The proposed certificate itself needs only the local incidence
# facts checked above, not any bound on the circumference.
for n in (3,4,5):
    for annuli in (1,2):
        tested = max_vertices = 0
        counts = Counter()
        for signature in product(alphabet,repeat=2*annuli):
            words = []
            for k in range(annuli):
                w = ["rl"[(i+k)%2] for i in range(n)]
                w[-1],w[0] = signature[2*k:2*k+2]
                words.append("".join(w))
            vertices,flips,*_ = check(words)
            counts[flips] += 1
            max_vertices = max(max_vertices,vertices)
            tested += 1
        print("n",n,"rings",annuli+1,"signatures certified",tested,
              "by flip count",dict(sorted(counts.items())),"max vertices",max_vertices,
              flush=True)
print("equal-pole rescue SSs/rlS: (order,flips,P/A/B,equal poles [annulus,cell],"
      " neighborhood diversity histogram)",check(("SSs","rlS")),flush=True)
```
