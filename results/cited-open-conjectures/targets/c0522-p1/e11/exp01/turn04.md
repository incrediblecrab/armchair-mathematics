```python
from collections import Counter
from functools import cache
from itertools import combinations
import networkx as nx

def mask(xs):
    return sum(1 << x for x in xs)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def pm(adj):
    @cache
    def p(s):
        if not s:
            return 1
        i = (s & -s).bit_length() - 1
        t = s ^ (1 << i)
        return sum(p(t ^ (1 << j)) for j in bits(adj[i] & t))
    return p

# The turn-2 six-edge example has a stronger, completion-independent test.
# Even deleting arbitrary other G-edges cannot repair it at Delta(H)<=9.
V = range(24)
E = set(combinations(V, 2))
B = range(5, 12)
P, Q = (12, 13), (14, 15)
H = {(i,j) for i in range(5) for j in B if (i,j) != (4,5)}
H |= {(i,j) for i in range(4) for j in (P if i < 2 else Q)}
H |= set((i,j) for i in P for j in Q)
H |= {(i,j) for i in range(6,11) for j in P+Q}
sat = {i for i in V if sum(i in e for e in H) == 9}
fixed = {e for e in E-H if set(e) & sat}
def adj(edges):
    return [mask(j for j in V if tuple(sorted((i,j))) in edges) for i in V]
p = pm(adj(E-H))
f = pm(adj(fixed))
S = {0,1,2,3,4,6,7,8,9,10,12,13}
Z = {5,11,*range(16,24)}
assert set(V)-S == Z | set(Q)
assert p(mask(S)) == 0
assert all(tuple(sorted((q,z))) in fixed for q in Q for z in Z)
W = [(0,1),(2,3),(6,7),(8,9),(12,13),(14,15)]
assert all(e in fixed for e in W)
U = {v for e in W for v in e}
assert len(U) == 12 and U.isdisjoint(Z)
print("Permanent bad S:", hex(mask(S)), p(mask(S)), "saturated vertices:", sorted(sat))
print("Z:", sorted(Z), "two vertices forced complete to Z:", Q)
print("Forced six-matching outside Z:", W, "p_fixed(V(W)):", f(mask(U)))
print("Closure at S forces matching number on Z <=3; extending W requires >=4.")

# Broaden the simultaneous six-ordinary-edge test. Rows 0,1 miss P and
# rows 2,3 miss Q (two disjoint outsider pairs); P x Q is in H. Seek a
# witness for edge 0--2 of the form {0,2}+C+P+Q, C=B-{b}, b in D.
# Include ALL possible H[C], rooted column locations, and B contacts;
# neither symmetry of the two vertices of P nor of Q is assumed.
# X (resp. Y) is the UNION of G-neighbors in C of the vertices of P (Q).
# If i in X and j in Y are distinct and C-{i,j} matches, use the other
# P and Q vertices on rows 2 and 0, respectively, to avoid the edge.
# Thus only X,Y avoiding this entire deletion relation can survive.
stats = Counter()
atlas_hits = Counter()
examples = {}
core_count = 0
for h in nx.graph_atlas_g():
    if len(h) != 6:
        continue
    c = [mask(j for j in range(6) if j != i and not h.has_edge(i,j))
         for i in range(6)]
    pc = pm(c)
    if not pc(63):
        continue
    core_count += 1
    rel = [mask(j for j in range(6)
                if i != j and pc(63 ^ (1 << i) ^ (1 << j))) for i in range(6)]
    union = [0]*64
    for X in range(1,64):
        bit = X & -X
        union[X] = union[X ^ bit] | rel[bit.bit_length()-1]
    # Each P/Q vertex has already spent 2+2 slots, hence must see >=1
    # of the six columns in G. The distinguished root y can be the
    # omitted column (y=6) or any of the six C columns.
    for X in range(1,64):
        allowed = 63 ^ union[X]
        Y = allowed
        while Y:
            need = [h.degree(i) + 2*int(not (X >> i & 1)) + 2*int(not (Y >> i & 1))
                    for i in range(6)]
            for y in range(7):
                if any(need[i] > 4 + (i == y) for i in range(6)):
                    continue
                key = (X.bit_count(), Y.bit_count(), (X & Y).bit_count())
                stats[key] += 1
                atlas_hits[h.number_of_edges()] += 1
                examples.setdefault(key, (sorted(h.edges()),list(bits(X)),list(bits(Y)),y))
            Y = (Y-1) & allowed
    pc.cache_clear()
print("Matchable six-column atlas cores:", core_count)
print("Surviving tuples counted once per atlas core, labeled unions and root location:")
print("(|X|,|Y|,intersection) -> count:", sorted(stats.items()))
print("H[C] edge count -> count:", sorted(atlas_hits.items()))
for key, obj in sorted(examples.items()):
    print("representative:", key, obj)
```
