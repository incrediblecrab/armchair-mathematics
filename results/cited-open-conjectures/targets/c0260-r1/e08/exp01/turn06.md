```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

def edge(u, v):
    return (min(u, v), max(u, v))

def cycle_edges(p):
    return [edge(x, p[(i+1) % len(p)]) for i, x in enumerate(p)]

F0 = [tuple(range(15))] + [tuple(range(o, o+11)) for o in (15, 26, 37)]
B = tuple(map(int, "012031201320123"))
W = tuple(map(int, "01201320123"))
letter = dict(enumerate(B))
plain = [(0,3), (5,8), (10,13), (4,9), (14,25), (36,47)]
expand = []
for h, o in enumerate((15,26,37)):
    letter.update((o+i, (c+h+2) % 3 if c != 3 else 3) for i,c in enumerate(W))
    plain.extend([(1+5*h,o+2), (2+5*h,o+7), (o+1,o+8)])
    expand.extend([(o+a,o+b) for a,b in [(0,5),(3,9),(4,6)]])
base = nx.Graph()
for p in F0:
    base.add_edges_from(cycle_edges(p))
base.add_edges_from(plain+expand)
assert all(d==3 for _,d in base.degree())

# Independent global oddness certificate: enumerate every base perfect
# matching. In a covering 2-factor each expanded diamond either forms an
# isolated even square, or a terminal-to-terminal spanning path (two ways).
# Thus suppressing the diamond preserves odd-cycle count in both cases.
A = [sum(1<<u for u in base[v]) for v in range(48)]
basehist, lifthist, fibers = Counter(), Counter(), Counter()
def enumerate_pm(rest):
    if rest:
        a = rest & -rest
        i = a.bit_length()-1
        ns = A[i] & rest
        while ns:
            b = ns & -ns
            ns ^= b
            j = b.bit_length()-1
            A[i] ^= b
            A[j] ^= a
            enumerate_pm(rest ^ a ^ b)
            A[i] |= b
            A[j] |= a
        return
    unseen = (1<<48)-1
    odd = 0
    while unseen:
        q = unseen & -unseen
        size = 0
        while q:
            b = q & -q
            q ^= b
            unseen ^= b
            size += 1
            q |= A[b.bit_length()-1] & unseen
        odd += size % 2
    k = sum((A[a] >> b) & 1 for a,b in expand)
    basehist[odd] += 1
    lifthist[odd] += 1<<k
    fibers[odd,k] += 1
enumerate_pm((1<<48)-1)
print("global 2-factor histograms: base",sorted(basehist.items()),
      "expanded",sorted(lifthist.items()),flush=True)
assert min(lifthist)==4

F = F0.copy()
M = list(plain)
for j,(a,b) in enumerate(expand):
    q = 48+4*j
    t = min(set(range(4))-{letter[a],letter[b]})
    assert letter[a] != letter[b]
    letter.update(zip(range(q,q+4),(letter[a],t,letter[b],t)))
    F.append(tuple(range(q,q+4)))
    M.extend([(a,q),(b,q+2),(q+1,q+3)])
M = sorted(edge(a,b) for a,b in M)
G = nx.Graph()
for p in F:
    G.add_edges_from(cycle_edges(p))
G.add_edges_from(M)
assert nx.is_connected(G) and len(G)==84 and all(d==3 for _,d in G.degree())
assert all(letter[a]==letter[b] for a,b in M)
L = nx.line_graph(G)
L = nx.relabel_nodes(L,{e:edge(*e) for e in L})
D = dict(nx.all_pairs_shortest_path_length(L))
original = {e:letter[e[0]] for e in M}
def opts(p, coloring):
    return [(e,c) for e in cycle_edges(p) for c in range(4)
            if all(d!=c or D[e][f]>=3 for f,d in coloring.items())]
def legal(t):
    return all(c!=d or D[e][f]>=3 for (e,c),(f,d) in combinations(t,2))
allopts = [opts(p, original) for p in F0]
assert legal(list(original.items()))
print("original full gap lists",allopts,"compatible of 81:",
      sum(legal(t) for t in product(*allopts)),flush=True)

# Distinguish an obstruction for the specified contraction coloring from one
# persisting under all recolorings of the SAME matching. Minimize changes.
cnf = WCNF()
var = {}
def one(labels):
    row = []
    for z in labels:
        var[z] = len(var)+1
        row.append(var[z])
    cnf.append(row)
    for x,y in combinations(row,2):
        cnf.append([-x,-y])
for e in M:
    one([(e,c) for c in range(4)])
for p in F0:
    one([(e,c) for e in cycle_edges(p) for c in range(4)])
for (e,c),(f,d) in combinations(var,2):
    if c==d and e!=f and D[e][f]<=2:
        cnf.append([-var[e,c],-var[f,d]])
for e,c in original.items():
    cnf.append([var[e,c]],weight=1)
with RC2(cnf) as rc:
    sol = rc.compute()
    assert sol is not None
    pos = set(sol)
    opt = rc.cost
chosen = {e:c for (e,c),v in var.items() if v in pos}
changes = [(e,original[e],chosen[e]) for e in M if chosen[e]!=original[e]]
newgaps = [(e,c) for e,c in chosen.items() if e not in original]
assert opt==len(changes) and len(newgaps)==4 and legal(list(chosen.items()))
print("minimum matching recolorings:",opt,"(edge,old,new):",changes,
      "new feasible gaps:",newgaps)

# Use ordinary colors 4,5; all four induced colors are 0,1,2,3 here.
for p in F:
    E = cycle_edges(p)
    ix = [i for i,e in enumerate(E) if e in chosen]
    assert len(ix)==len(p)%2
    start = ix[0]+1 if ix else 0
    for j in range(len(p)-len(ix)):
        chosen[E[(start+j)%len(p)]] = 4+(j%2)
assert len(chosen)==126 and set(chosen)==set(D)
assert all(c!=d or D[e][f]>=(3 if c<4 else 2)
           for (e,c),(f,d) in combinations(chosen.items(),2))
print("verified lex-edge word, ordinary 4,5:",
      ''.join(str(chosen[e]) for e in sorted(chosen)))
```
