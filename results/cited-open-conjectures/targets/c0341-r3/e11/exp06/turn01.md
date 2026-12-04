```python
from itertools import combinations
from collections import Counter
import networkx as nx

G = nx.Graph()
for i in range(3):
    j = (i + 1) % 3
    G.add_edges_from([(i,j),(i+3,j+3),(i,i+3)])
    G.add_edges_from((6+i,v) for v in (i,j,i+3,j+3))
E = sorted(tuple(sorted(e)) for e in G.edges())
assert len(E) == 21 and nx.check_planarity(G)[0]
cuts = [tuple(((m >> u) ^ (m >> v)) & 1 for u,v in E) for m in range(256)]

# Positions on C_g. If two positions coincide, use an even path of
# length 2 instead of 0; its complementary odd path has length g-2.
def label(g,x,y):
    d = (y-x) % g
    return max(1, (g-d if d % 2 else d)//2)

# Verify eligibility for EVERY position profile, including coincidences:
# all signed triangle inequalities hold on the complete terminal graph;
# adding triangles along chords gives every signed-cycle inequality.
for g in (9,11):
    for x in range(g):
        for y in range(g):
            a,b,c = label(g,0,x),label(g,x,y),label(g,y,0)
            assert max(a-b-c,b-a-c,c-a-b,a+b+c-g) <= 0

# Exact feasible solution of the unrestricted 512-mask LP: push the
# eleven rotated independent 5-sets onto the terminals, mass 4/5 per
# rotation, then add mass 1/5 to mask 0. Check in units of 1/5.
rot = [{(r+2*i)%11 for i in range(5)} for r in range(11)]
assert 4*len(rot)+1 == 45
for x in range(11):
    assert 4*sum(x in s for s in rot) == 20
    for y in range(11):
        q = label(11,x,y)
        r5 = 4*sum(x in s and y in s for s in rot)
        assert 5*(4-q) <= r5 <= 5*(5-q)

cycles = []
def visit(path):
    u = path[-1]
    if len(path) >= 3 and G.has_edge(u,path[0]) and path[1] < u:
        cycles.append(tuple(path))
    for v in sorted(G[u]):
        if v > path[0] and v not in path:
            visit(path+[v])
for u in range(9):
    visit([u])

# c is +1 on F, -1 on C\F, zero elsewhere. Compute BOTH support
# maxima exactly whenever the k=4 box-optimal face is reachable.
# The cut maximum is |F|-1 by even parity; omit any one edge of F
# and propagate the resulting even cut prescription around C.
def attain(C, F, g):
    n = len(C)
    steps = [1 if i in F else 2 for i in range(n)]
    excess = sum(steps)-g
    for i in range(n):
        change = min(excess,2*steps[i])
        steps[i] -= change
        excess -= change
    assert excess == 0 and sum(steps) == g
    pos = [0]*9
    for i in range(1,n):
        pos[C[i]] = (pos[C[i-1]]+steps[i-1]) % g
    q = tuple(label(g,pos[u],pos[v]) for u,v in E)
    for i in range(n):
        a,b = C[i],C[(i+1)%n]
        assert label(g,pos[a],pos[b]) == ((g-1)//2 if i in F else 1)
    return q,tuple(pos)

counts = Counter()
profiles = set()
example = None
for C in cycles:
    n = len(C)
    for f in range(1,n+1,2):
        ell = f + 2*(n-f)
        if ell < 11:
            continue
        for indices in combinations(range(n),f):
            F = set(indices)
            p,_ = attain(C,F,9)
            q,pos = attain(C,F,11)
            bound = 4*f-(n-f) + (f-1)
            assert 5*f-(n-f) == bound+1
            counts[n,f] += 1
            profiles.add(q)
            if example is None or (n,C,indices) < example[0]:
                example = ((n,C,indices),p,q,pos,bound)

key,p,q,pos,bound = example
n,C,indices = key
c = [0]*len(E)
for i in range(n):
    c[E.index(tuple(sorted((C[i],C[(i+1)%n]))))] = 1 if i in indices else -1
dot = lambda a,b: sum(x*y for x,y in zip(a,b))
mask5 = Counter({0:1})
for s in rot:
    mask5[sum(1<<v for v in range(9) if pos[v] in s)] += 4
print("edges:",E)
print("simple cycle counts:",sorted(Counter(map(len,cycles)).items()))
print("chordless counts:",sorted(Counter(len(C) for C in cycles if G.subgraph(C).number_of_edges()==len(C)).items()))
print("strictly separated directions by (cycle length,positive edges):",sorted(counts.items()))
print("directions:",sum(counts.values()),"distinct constructed outside profiles:",len(profiles))
print("example cycle, positive indices:", C,indices)
print("p3, q4:", ''.join(map(str,p)), ''.join(map(str,q)))
print("support P3, D, P4:",dot(c,p),max(dot(c,d) for d in cuts),dot(c,q))
print("terminal positions, mask masses times 5:",pos, sorted(mask5.items()))
```
