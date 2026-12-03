```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Minisat22

# Can the exact annulus filter be realized by closing its outer boundary
# to a sphere, without changing any cap-interior neighborhood?
C = range(4)
r = (1,2,5,8,11,14,17,16,13,10,7,4)
slit = (2,4,5,7,8,10,11,13,14,16)
G = nx.Graph((i,j) for i in range(20) for j in range(i+1,min(20,i+4)))
G.remove_edges_from(zip(slit,slit[1:]))
q = tuple(range(20,32,2))
v = tuple(range(21,32,2))
guards = {}

for j in range(6):
    a,b,c = (r[(2*j+k)%12] for k in range(3))
    u,t = q[j],q[(j+1)%6]
    for f in ((a,b,u),(b,c,u),(c,u,v[j]),(c,v[j],t)):
        G.add_edges_from(combinations(f,2))
    for k,f in enumerate(((a,b,u),(b,c,u))):
        g = 32+2*j+k
        guards[g] = f
        G.add_edges_from((g,z) for z in f)

# Cut off the six odd outer vertices by exterior chords; cone the
# remaining hexagon. The last guard makes lifting lossless even if
# the colors on the six q's alternate between just two colors.
T = G.copy()
h, extra = 44,45
for j in range(6):
    T.add_edge(q[j],q[(j+1)%6])
    T.add_edge(h,q[j])
T.add_edges_from((extra,z) for z in (h,q[0],q[1]))

def face_lengths(g):
    ok,em = nx.check_planarity(g)
    assert ok
    seen = set()
    return Counter(len(em.traverse_face(a,b,seen)) for a in em
                   for b in em[a] if (a,b) not in seen)

print("disk and completed sphere (V,E,face lengths):",
      [(len(g),g.number_of_edges(),dict(face_lengths(g))) for g in (G,T)])
assert face_lengths(T) == {3:2*len(T)-4}
changed = {z for z in G if set(G[z]) != set(T[z])}
assert changed == set(q)
assert all(set(G[v[j]]) == {q[j],r[(2*j+2)%12],q[(j+1)%6]}
           for j in range(6))
assert all(set(T[g]) == set(f) for g,f in guards.items())
assert changed <= set().union(*(set(f) for f in guards.values()))
print("old vertices with changed neighborhoods:",sorted(changed))

# Local exhaustive projection certificate, independent of the cap.
# The two guards and the odd outer vertex force exactly these three
# rainbow triples. Giving each guard its missing color then satisfies
# all touched old corners, without using added edges or any cap edges.
local = Counter()
for a,b,c,u,t in product(C,repeat=5):
    L = a!=b and b!=c and u not in (a,b,c) and t!=c and t!=u
    triples = ((a,b,u),(b,c,u),(c,u,t))
    forced = all(len(set(f))==3 for f in triples)
    assert forced == L
    if not L:
        continue
    for f in triples[:2]:
        g, = set(C)-set(f)
        assert all(len({g,f[i-1],f[(i+1)%3]})==3 for i in range(3))
    local[a==c] += 1
print("accepted sector tuples (a,b,c,q_j,q_next), by a==c:",dict(local))

def var(z,k):
    return 4*z+k+1

def cnf(g):
    clauses = []
    for z in g:
        clauses.append([var(z,k) for k in C])
        clauses.extend([-var(z,k),-var(z,l)] for k,l in combinations(C,2))
        for A in combinations(C,min(3,g.degree(z))-1):
            clauses.append([var(y,k) for y in g[z] for k in C if k not in A])
    return clauses

def words(w=(0,1)):
    if len(w)==12:
        if w[-1]!=w[0]:
            yield w
        return
    for k in range(min(3,max(w)+1)+1):
        if k!=w[-1]:
            yield from words(w+(k,))

def list_count(w):
    lists = [set(C)-{w[2*j],w[2*j+1],w[(2*j+2)%12]} for j in range(6)]
    total = 0
    for first in lists[0]:
        p = {first:1}
        for L in lists[1:]:
            p = {k:sum(n for l,n in p.items() if k!=l) for k in L}
        total += sum(n for k,n in p.items() if k!=first)
    return total

def decode(sat,g):
    pos = set(sat.get_model())
    return {z:next(k for k in C if var(z,k) in pos) for z in g}

def fails(g,col):
    return [z for z in g if len({col[y] for y in g[z]}) < min(3,g.degree(z))]

def project(col):
    out = {z:col[z] for z in G}
    for g,f in guards.items():
        out[g], = set(C)-{out[z] for z in f}
    return out

def lift(col):
    out = dict(col)
    assert out[q[0]] != out[q[1]]  # forced by N(v[0])
    out[h] = min(set(C)-{out[q[0]],out[q[1]]})
    out[extra], = set(C)-{out[h],out[q[0]],out[q[1]]}
    return out

hist = Counter()
labeled = Counter()
profile_count = 0
with Minisat22(bootstrap_with=cnf(G)) as sd, Minisat22(bootstrap_with=cnf(T)) as st:
    for w in words():
        fixes = [var(z,k) for z,k in zip(r,w)]
        n = list_count(w)
        key = (n>0,sd.solve(assumptions=fixes),st.solve(assumptions=fixes))
        hist[key] += 1
        weight = 12 if max(w)==1 else 24
        labeled[key] += weight
        profile_count += n*weight
        assert key[0]==key[1]==key[2]
        if n:
            assert not fails(G,project(decode(st,T)))
            assert not fails(T,lift(decode(sd,G)))
    # Is merely restricting a sphere coloring sound without the guard repair?
    restrict_example = None
    for z in q:
        if st.solve(assumptions=[-var(y,k) for y in G[z] for k in (2,3)]):
            col = decode(st,T)
            repaired = project(col)
            restrict_example = (z,''.join(str(col[i]) for i in range(len(T))),
                                sorted(fails(G,col)),sorted(fails(G,repaired)))
            assert not restrict_example[-1]
            break

print("(six-list, actual disk SAT, actual sphere SAT): orbit counts",dict(hist))
print("labeled counts",dict(labeled),"accepted labeled (rim word,q-word) pairs",profile_count)
print("sphere witness requiring repair (target, coloring, failures before/after):",restrict_example)
```
