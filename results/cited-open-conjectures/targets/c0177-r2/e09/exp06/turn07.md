```python
from itertools import product, combinations
from collections import Counter, defaultdict
from math import prod
import networkx as nx
from pysat.solvers import Solver

R = (1,1,2,3)
P = [p for p in product(*(range(r+1) for r in R)) if p.count(0)==1]
def encode(row):
    return sum(1<<P.index(tuple(map(int,s))) for s in row.split())

tri = {0x1738e,0x1f3cf,0x1b3cf,0x1e38e,0x1638e,0x1e186,0x1d34d,
       0x18104,0x730c,0x1530c,0x1728a,0x1c30c,0x1f38e}
pent = {encode(row) for row in [
    '0111 0112 0113 0121 0122 0123 1011 1012 1013 1021 1022 1023 1101 1102 1103 1110 1120',
    '0111 0112 0113 0121 0122 0123 1011 1012 1013 1021 1022 1023 1101 1102 1103 1120',
    '0111 0113 0121 0122 0123 1011 1013 1021 1022 1023 1101 1102 1103 1110 1120',
    '0111 0112 0113 0121 0122 0123 1011 1012 1013 1021 1022 1023 1102 1103 1110 1120',
    '0111 0112 0113 0123 1011 1012 1013 1023 1102 1103 1120',
    '0112 0113 0121 0122 1012 1013 1021 1022 1101 1102 1103 1110 1120',
    '0111 0112 0113 0121 0122 0123 1011 1012 1013 1021 1022 1023 1101 1102 1110 1120',
    '0112 0113 0121 0122 0123 1012 1013 1021 1022 1023 1101 1102 1103 1110 1120']}
pool = tri|pent|{0x16fff,0x17eba}
assert len(pool)==23

# For two-high hub labels, only the arms at A and B can obstruct.
# The three bits are support at A near B, at B near A, and at A far from B.
groups = defaultdict(list)
ps = {}
for t in sorted(pool):
    s = ps[t] = [p for k,p in enumerate(P) if t>>k&1]
    assert any(p[2]==2 for p in s) and any(p[3]==3 for p in s)
    assert all(any(p[c]==0 and p[3]>=2 for p in s) for c in (0,1))
    role = (any(p[2]==2 and p[3]>=2 for p in s),
            any(p[3]==3 and p[2]>=1 for p in s),
            any(p[2]==2 and p[3]>=1 for p in s))
    groups[role].append(t)
for role,ts in sorted(groups.items()):
    print('near A, near B, far A',tuple(map(int,role)),len(ts),list(map(hex,ts)))

H = {}
for n in (3,5):
    D = [[min(abs(i-j),n-abs(i-j)) for j in range(n)] for i in range(n)]
    H[n] = [h for h in product(range(4),repeat=n)
            if all(h[i]!=h[j] or D[i][j]>R[h[i]] for i,j in combinations(range(n),2))]
    local_checks = 0
    for role,ts in groups.items():
        for t,h,i in product(ts,H[n],range(n)):
            local_checks += 1
            good = [p for p in ps[t] if all(p[c]+1+D[i][j]>R[c] for j,c in enumerate(h))]
            if h[i]<2:
                # This choice avoids every cross-arm B conflict, regardless of the hub labels.
                assert any(p[1-h[i]]==0 and p[3]>=2 for p in good)
            if 2 not in h or 3 not in h:
                assert good
            else:
                assert all(p[3]!=0 for p in good)
                a,b = h.index(2),h.index(3)
                want = True
                if i==a:
                    want = role[0] if D[a][b]==1 else role[2]
                elif i==b and D[a][b]==1:
                    want = role[1]
                assert bool(good)==want
    hist = Counter()
    for roles in product(groups,repeat=n):
        near = sum(roles[a][0] and roles[b][1] for a,b in product(range(n),repeat=2) if D[a][b]==1)
        far = sum(roles[a][2] for a,b in product(range(n),repeat=2) if D[a][b]==2)
        survivors = 4*n + 2*near + 4*far
        hist[survivors] += prod(len(groups[r]) for r in roles)
    assert sum(hist.values())==23**n
    print('C',n,'local role checks',local_checks,'ordered tuples',sum(hist.values()),
          'min/max',min(hist),max(hist),'minimizers',hist[min(hist)])
print('pentagon minimizer arms exactly',list(map(hex,sorted(t for r,ts in groups.items() if not r[2] for t in ts))))

# Intact 70-vertex minimum: five triangle-capped opened Petersen arms.
# Within each arm 0..4 is the outer pentagon and 5..9 the inner pentagram.
arm = nx.Graph()
for i in range(5):
    arm.add_edges_from([(i,(i+1)%5),(i,i+5),(i+5,5+(i+2)%5)])
arm.remove_edge(0,1)
nx.add_cycle(arm,[10,11,12])
arm.add_edges_from([(0,11),(1,12)])
g = nx.cycle_graph(5)
for i in range(5):
    off = 5+13*i
    g.update(nx.relabel_nodes(arm,lambda v:v+off))
    g.add_edge(i,off+10)
assert nx.is_connected(g) and set(dict(g.degree()).values())=={3}
ds = dict(nx.all_pairs_shortest_path_length(g))
def x(v,c):
    return 4*v+c+1
cl = []
for v in sorted(g):
    cl.append([x(v,c) for c in range(4)])
    cl.extend([-x(v,c),-x(v,k)] for c,k in combinations(range(4),2))
for v,w in combinations(sorted(g),2):
    cl.extend([-x(v,c),-x(w,c)] for c,r in enumerate(R) if ds[v][w]<=r)
counts = Counter()
witness = None
with Solver(name='g3',bootstrap_with=cl) as s:
    assert s.solve()
    for h in H[5]:
        yes = s.solve(assumptions=[x(i,c) for i,c in enumerate(h)])
        assert yes==(2 not in h or 3 not in h)
        counts[h.count(2),h.count(3),yes] += 1
        if yes and witness is None:
            m = set(s.get_model())
            witness = [next(c for c in range(4) if x(v,c) in m) for v in sorted(g)]
mins = [min(ds[v][w] for v,w in combinations(sorted(g),2) if witness[v]==witness[w]==c) for c in range(4)]
assert all(d>r for d,r in zip(mins,R))
print('intact vertices, edges, clauses',len(g),g.number_of_edges(),len(cl),
      'counts (#A,#B,SAT)',dict(counts))
print('witness (hub then five arms)',''.join(map(str,witness[:5])),
      *[''.join(map(str,witness[5+13*i:18+13*i])) for i in range(5)],'minima',mins)
```
