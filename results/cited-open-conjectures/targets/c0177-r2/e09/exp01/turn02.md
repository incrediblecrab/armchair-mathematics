```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from time import monotonic

# Try to certify whole subcubes of expansion choices with one colouring template.
# A template gives both an ordinary colour and a nine-colour expanded alternative
# at each free site. Template UNSAT is NOT an instance refutation.
R = (1, 1, 2, 3)
H = nx.cycle_graph(16)
H.add_edges_from([(0,2),(4,6),(8,10),(12,14),(1,3),(5,9),(7,15),(11,13)])
FULL = (1 << 16) - 1
port = {(i,j): 10*i+7+k for i in H for k,j in enumerate(sorted(H[i]))}

def intact(mask):
    G = nx.Graph()
    def end(i,j):
        return port[i,j] if mask >> i & 1 else 10*i
    for i in H:
        if mask >> i & 1:
            for j in range(6):
                G.add_edge(10*i+1+j, 10*i+1+(j+1)%6)
                G.add_edge(10*i+1+j, 10*i+7+j%3)
    G.add_edges_from((end(i,j),end(j,i)) for i,j in H.edges())
    assert len(G) == 16+8*mask.bit_count() and all(d == 3 for _,d in G.degree())
    return G

# The union graph contains both alternatives. Record a forbidden colour pair
# only with the site choices required by a particular simple path of length <=3.
U = nx.Graph()
for i in H:
    for j in range(6):
        U.add_edge(10*i+1+j,10*i+1+(j+1)%6)
        U.add_edge(10*i+1+j,10*i+7+j%3)
for i,j in H.edges():
    for a in (10*i,port[i,j]):
        for b in (10*j,port[j,i]):
            U.add_edge(a,b)
assert len(U) == 160
def var(v,c):
    return 4*v+c+1

paths = set()
def walk(path, ones, zeros):
    start, v = path[0], path[-1]
    bit = 1 << (v//10)
    if v%10:
        ones |= bit
    else:
        zeros |= bit
    if ones & zeros:
        return
    d = len(path)-1
    if start < v:
        for c,r in enumerate(R):
            if d <= r:
                paths.add((-var(start,c), -var(v,c), ones, zeros))
    if d < 3:
        for w in U[v]:
            if w not in path:
                walk(path+(w,),ones,zeros)
for v in U:
    walk((v,),0,0)
paths = sorted(paths)

def template(ones, zeros):
    nodes = [v for v in range(160)
             if not ((zeros if v%10 else ones) >> (v//10) & 1)]
    cls = []
    for v in nodes:
        row = [var(v,c) for c in range(4)]
        cls.append(row)
        cls.extend([-a,-b] for a,b in combinations(row,2))
    cls.extend(sorted({(a,b) for a,b,o,z in paths if not (o & zeros or z & ones)}))
    with Solver(name='g4', bootstrap_with=cls) as s:
        if (ones|zeros) == FULL:
            result = s.solve()
        else:
            s.conf_budget(8000)
            result = s.solve_limited()
        if result is not True:
            return result, None
        pos = set(x for x in s.get_model() if x > 0)
    colours = {}
    for v in nodes:
        c, = [c for c in range(4) if var(v,c) in pos]
        colours[v] = c
    return True, colours

def verify_cube(ones, zeros, colours):
    # For any forbidden pair in any member, contract every optionally
    # expanded block except its endpoint blocks. Endpoints remain distinct
    # and their distance cannot increase. Thus <=2 extra expansions suffice
    # for an independent, exhaustive check of this positive certificate.
    free = [i for i in H if not ((ones|zeros)>>i & 1)]
    checked = 0
    for k in range(min(2,len(free))+1):
        for extra in combinations(free,k):
            m = ones | sum(1<<i for i in extra)
            G = intact(m)
            assert all(v in colours for v in G)
            for u,ds in nx.all_pairs_shortest_path_length(G,cutoff=3):
                c = colours[u]
                assert all(d > R[c] for v,d in ds.items() if u < v and colours[v] == c)
            checked += 1
    return checked

order = [0,1,2,4,5,6,8,9,10,12,13,14,3,7,11,15]
pending = [(0,0)]
stats, depths = Counter(), Counter()
certs = []
covered = checks = 0
t0 = monotonic()
while pending and monotonic()-t0 < 205:
    ones,zeros = pending.pop()
    result,colours = template(ones,zeros)
    stats[str(result)] += 1
    if result is True:
        checks += verify_cube(ones,zeros,colours)
        depth = (ones|zeros).bit_count()
        covered += 1 << (16-depth)
        depths[depth] += 1
        certs.append((ones, zeros, colours))
    elif (ones|zeros) == FULL:
        assert result is False
        print("UNRESTRICTED UNSAT CANDIDATE; requires independent refutation:",
              [i for i in H if ones>>i&1], flush=True)
        break
    else:
        i = next(i for i in order if not ((ones|zeros)>>i & 1))
        pending.extend([(ones|(1<<i),zeros), (ones,zeros|(1<<i))])
    if sum(stats.values()) == 1:
        print("root template status", result, flush=True)

print("template solves", dict(stats), "certified cubes by fixed-site count", dict(depths))
print("certified labelled subsets", covered, "/ 65536; intact graphs used for certificate checks",
      checks, "pending cubes", len(pending), "seconds", round(monotonic()-t0,2))
for ones,zeros,col in certs[:12]:
    print("cube (1=expand,0=ordinary,*=either) in site order:",
          ''.join('1' if ones>>i&1 else '0' if zeros>>i&1 else '*' for i in H))
    print("ordinary/expanded alternatives (dash=inactive):",
          ' '.join((str(col[10*i]) if 10*i in col else '-')+'/'+
                   (''.join(str(col[10*i+j]) for j in range(1,10)) if 10*i+1 in col else '-')
                   for i in H))
```
