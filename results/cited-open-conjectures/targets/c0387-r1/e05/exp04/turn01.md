```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations
from math import comb
import networkx as nx

# Mask bits 1,2,4 select the three routes in the order given.
# Suffix s means z=d; otherwise z=c. For mask 2 alone these are isomorphic.
types = [(m, s) for m in range(1, 8)
         for s in range(1 + int(m in (3, 6, 7)))]

def label(T):
    return tuple(str(m) + ("s" if s else "") for m, s in T)

def configuration(T):
    arcs = {(0, 1), (1, 2), (2, 0)}
    for i, (m, s) in enumerate(T):
        c, f = 3 + 2*i, 4 + 2*i
        arcs.update(permutations((0, c, f), 2))
        if m & 1:
            arcs.add((c, 2))
        if m & 2:
            arcs.add((1, f if s else c))
        if m & 4:
            arcs.update(((2, c), (c, 1)))
    d = 2*len(T) + 2
    # Delete coordinate o from e_head-e_tail. Balanced base 16 is
    # collision-free for sums of <=5 arcs: differences have digits <=10.
    e = [0] + [16**j for j in range(d)]
    A = [None] + sorted(arcs)
    V = [0] + [e[v]-e[u] for u, v in A[1:]]
    return A, V

def profile(V, d):
    S, L = {0}, [1]
    for k in range(d//2):
        S = {x+y for y in V for x in S}
        L.append(len(S))
    h, g = [], []
    for i in range(len(L)):
        h.append(sum((-1)**j * comb(d+1, j) * L[i-j] for j in range(i+1)))
        g.append(h[i] - sum(comb(d-2*j, i-j)*g[j] for j in range(i)))
    return tuple(L), tuple(h + h[-2::-1]), tuple(g)

def obstruction(C, A):
    # For arc columns, incidence rank is the forest rank. On a
    # unicyclic component the homogenizing row evaluates on the
    # primitive cycle relation as its signed length.
    adj = defaultdict(list)
    cycles = []
    for j in sorted(C):
        if A[j] is None:
            continue
        u, v = A[j]
        stack, pot = [u], {u: 0}
        while stack:
            w = stack.pop()
            for z, delta in adj[w]:
                if z not in pot:
                    pot[z] = pot[w]+delta
                    stack.append(z)
        if v in pot:
            cycles.append(abs(1-pot[v]))
        else:
            adj[u].append((v, 1))
            adj[v].append((u, -1))
    if len(cycles) >= 2 or (cycles and (0 in C or cycles[0] == 0)):
        return "dependent"
    if cycles and cycles[0] > 1:
        return "index " + str(cycles[0])
    return None

def forced_test(A, V):
    pairs = list(combinations_with_replacement(range(len(V)), 2))
    mult = Counter(V[i]+V[j] for i,j in pairs)
    G = nx.Graph()
    G.add_nodes_from(range(len(V)))
    G.add_edges_from((i,j) for i,j in pairs if i != j and mult[V[i]+V[j]] == 1)
    for C in nx.find_cliques(G):
        if obstruction(C, A):
            C = sorted(C)
            for j in C[:]:
                D = [i for i in C if i != j]
                if obstruction(D, A):
                    C = D
            return obstruction(C, A), [A[j] for j in C]
    return "passes", None

for n in (2, 3):
    d = 2*n+2
    rows, outcomes, examples = [], Counter(), {}
    for T in combinations_with_replacement(types, n):
        A, V = configuration(T)
        L, h, g = profile(V, d)
        rows.append((g, label(T), L, h))
        if min(g) < 0:
            reason, witness = forced_test(A, V)
            outcomes[reason] += 1
            examples.setdefault(reason, (label(T), L, h, g, witness))
            if reason == "passes":
                print("SURVIVOR", label(T), L, h, g, flush=True)
    print("n", n, "classes", len(rows), "distinct gamma", len({r[0] for r in rows}))
    print("coordinate ranges", [(min(r[0][j] for r in rows), max(r[0][j] for r in rows))
                                for j in range(1, n+2)])
    print("negative", sum(min(r[0])<0 for r in rows),
          "zero but nonnegative", sum(min(r[0])==0 for r in rows),
          "forced outcomes", dict(outcomes))
    print("minimum top coefficient example (gamma, types, L, h*)",
          min(rows, key=lambda r: (r[0][-1], r[0], r[1])))
    print("negative examples", examples, flush=True)
```
