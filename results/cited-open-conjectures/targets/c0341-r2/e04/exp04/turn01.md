```python
from collections import Counter, defaultdict, deque
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Solver

# A port is an ordered pair (shared terminal, other terminal).
# F[x,y] excludes the two port vertices themselves.
bits = list(product(range(2), repeat=2))

def path_value(length, x, y):
    best = -1
    for interior in product(range(2), repeat=length-1):
        p = (x,) + interior + (y,)
        if not any(a*b for a, b in zip(p, p[1:])):
            best = max(best, sum(interior))
    return best

F = {(x,y): path_value(5,x,y) for x,y in bits}
def transfer(F):
    return {(x,y): max(d+p+q+path_value(3,y,d)+F[p,q]
                       for d,p,q in product(range(2), repeat=3)
                       if not ((x or d) and (p or q)))
            for x,y in bits}

TF = transfer(F)
print("Arm states 00,01,10,11: cap", list(F.values()), "one more square", list(TF.values()))
assert all(TF[z] == F[z]+2 for z in bits)  # additive homogeneity gives every arm length

# Also compute the exact (5:2)-color extension relation of an arbitrary arm.
colors = [sum(1 << i for i in p) for p in combinations(range(5), 2)]
adj = {(x,y) for x in colors for y in colors if not x & y}
walk = {0: {(x,x) for x in colors}}
for n in range(1,6):
    walk[n] = {(x,z) for x,y in walk[n-1] for z in colors if (y,z) in adj}
R = walk[5]
TR = {(x,y) for x in colors for y in colors
      if any((y,d) in walk[3] and (p,q) in R
             for d in colors for p in colors if (x,p) in adj and (d,p) in adj
             for q in colors if (x,q) in adj and (d,q) in adj)}
print("Arm color relations: cap, extended, identical:", len(R), len(TR), R == TR)
assert R == TR

# Three central squares. L_i and R_i are the opposite pairs of K_2,2.
# R_i[0] = L_(i+1)[0]; the other terminals are joined by a three-edge path.
L = [(i,4+i) for i in range(3)]
B = [(i+1,7+i) for i in range(3)]
G = nx.Graph()
for l,b in zip(L,B):
    G.add_edges_from(product(l,b))
for i in range(2):
    nx.add_path(G, [B[i][1],10+i,12+i,L[i+1][1]])
nx.add_path(G, [L[0][0],14,15,16,17,L[0][1]])
nx.add_path(G, [B[2][0],18,19,20,21,B[2][1]])
assert set(G) == set(range(22))

def profile(H, rim):
    rm = {v: 1 << i for i,v in enumerate(rim)}
    nb = [sum(1 << u for u in H[v]) for v in range(len(H))]
    out = {}
    def visit(avail, mask, size):
        if size > out.get(mask, -1):
            out[mask] = size
        while avail:
            bit = avail & -avail
            avail -= bit
            v = bit.bit_length()-1
            visit(avail & ~nb[v], mask | rm.get(v,0), size+1)
    visit((1 << len(H))-1, 0, 0)
    return out  # absent masks have value -infinity

def odd_girth(H):
    ix = {v:i for i,v in enumerate(H)}
    cover = [[] for _ in range(2*len(H))]
    for u,v in H.edges:
        for b in (0,1):
            a,c = 2*ix[u]+b, 2*ix[v]+(1-b)
            cover[a].append(c)
            cover[c].append(a)
    best = float("inf")
    for start in range(0,len(cover),2):
        dist = {start:0}
        queue = deque([start])
        while queue:
            u = queue.popleft()
            if u == start+1:
                best = min(best,dist[u])
                break
            for v in cover[u]:
                if v not in dist:
                    dist[v] = dist[u]+1
                    queue.append(v)
    return best

def coloring(H):
    ix = {v:i for i,v in enumerate(H)}
    def var(v,c):
        return 1+5*ix[v]+c
    with Solver(name="g3") as sat:
        for v in H:
            row = [var(v,c) for c in range(5)]
            for four in combinations(row,4):
                sat.add_clause(list(four))
            for three in combinations(row,3):
                sat.add_clause([-z for z in three])
        for u,v in H.edges:
            for c in range(5):
                sat.add_clause([-var(u,c),-var(v,c)])
        u,v = next(iter(H.edges))
        for vertex,c in [(u,0),(u,1),(v,2),(v,3)]:
            sat.add_clause([var(vertex,c)])
        if not sat.solve():
            return None
        pos = set(sat.get_model())
    sets = {v:sum(1 << c for c in range(5) if var(v,c) in pos) for v in H}
    assert all(m.bit_count() == 2 for m in sets.values())
    assert all(not (sets[u] & sets[v]) for u,v in H.edges)
    return sets

# e,f select the deleted central edge L_1[e] B_1[f].
# u,v select the incident heptagons' routes through the neighboring squares.
# Include all local label/reflection choices, using identical disks in each gluing.
groups = defaultdict(list)
total = Counter()
for e,f,u,v in product(range(2), repeat=4):
    H = G.copy()
    H.remove_edge(L[1][e], B[1][f])
    left = [L[1][0],L[0][u],B[0][1],10,12,L[1][1]]
    right = [B[1][0],B[2][v],L[2][1],13,11,B[1][1]]
    rim = (left[::-1] if e else left) + (right[::-1] if f else right)
    assert len(set(rim)) == 12 and all(H.has_edge(rim[i-1],rim[i]) for i in range(12))
    facial = H.copy()
    facial.add_edges_from((22,x) for x in rim)
    assert nx.check_planarity(facial)[0]
    m = profile(H,rim)
    hist = Counter()
    details = []
    for sign,r in product((1,-1),range(12)):
        pi = [(r+sign*i)%12 for i in range(12)]
        def perm(s):
            return sum(1 << pi[i] for i in range(12) if s >> i & 1)
        M = max(a+m[p] for s,a in m.items() if (p:=perm(s)) in m)
        identify = {rim[j]:rim[i] for i,j in enumerate(pi)}
        other = {x:identify.get(x,22+x) for x in H}
        Q = H.copy()
        Q.add_edges_from((other[x],other[y]) for x,y in H.edges)
        assert len(Q) == 32 and nx.number_of_selfloops(Q) == 0
        og = odd_girth(Q)
        ok = None if og < 7 else coloring(Q) is not None
        key = (og,M-18,2*44-5*M,ok)
        hist[key] += 1
        total[key] += 1
        details.append((sign,r,og,M))
    label = ''.join(map(str,(e,f,u,v)))
    groups[(len(m),max(m.values()),tuple(sorted(hist.items())))].append(label)
    if label == "0000":
        print("0000: (sign,shift,odd_girth,M) =", details)

for (nmask,alpha,hist),labels in groups.items():
    print("choices", ",".join(labels), "feasible masks", nmask, "disk alpha", alpha,
          "(odd_girth,h,D,verified_5:2): count", dict(hist))
print("All labeled base gluings:", dict(sorted(total.items())))
```
