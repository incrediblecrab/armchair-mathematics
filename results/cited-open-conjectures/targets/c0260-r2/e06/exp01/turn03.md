```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

# Seek a short, SAT-free-to-verify certificate for all 264 ordered seed
# deletions. Each certificate word colors the intact seed. Delete a root,
# keep every surviving color, and test whether ordinary pendants yield T
# up to palette permutation. One word can certify many inequivalent roots.
seed = b"kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W"
G = nx.from_graph6_bytes(seed)
E = sorted(tuple(sorted(e)) for e in G.edges())
idx = {e:i for i,e in enumerate(E)}
def ei(u,v): return idx[tuple(sorted((u,v)))]
autos = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
flags = [(r,c) for r in G for c in G[r]]
def orbkey(r,c): return min((g[r],g[c]) for g in autos)
orbits = {}
for r,c in flags:
    orbits.setdefault(orbkey(r,c),[]).append((r,c))
keys = sorted(orbits)
print("root/distinguished-port orbits",len(keys),flush=True)

def check(H, colors):
    assert set(colors) == {tuple(sorted(e)) for e in H.edges()}
    assert all(0 <= c < 6 for c in colors.values())
    for c in range(6):
        edges = [e for e,h in colors.items() if h == c]
        ends = {v for e in edges for v in e}
        assert len(ends) == 2*len(edges)
        if c >= 2:
            assert H.subgraph(ends).number_of_edges() == len(edges)

def hits(digits):
    check(G,dict(zip(E,digits)))
    ans = set()
    for r,c in flags:
        a,b = sorted(set(G[r])-{c})
        A,B,C = [{digits[ei(u,v)] for v in G[u] if v!=r} for u in (a,b,c)]
        common_ordinary = A & B & {0,1}
        if len(common_ordinary)!=1 or len(C)!=2 or min(C)<2:
            continue
        o = next(iter(common_ordinary))
        if (A|B)-{o} != C or len(A & C)!=1 or len(B & C)!=1:
            continue
        p = 1-o
        H = G.copy()
        H.remove_node(r)
        cols = {e:d for e,d in zip(E,digits) if r not in e}
        for i,v in enumerate((a,b,c)):
            H.add_edge(v,44+i)
            cols[v,44+i] = p
        check(H,cols)
        ans.add((r,c))
    return ans

F = []
def x(i,h): return 1+6*i+h
for i in range(len(E)):
    F.append([x(i,h) for h in range(6)])
    F.extend([-x(i,h),-x(i,k)] for h,k in combinations(range(6),2))
for i,j in combinations(range(len(E)),2):
    if set(E[i]) & set(E[j]):
        cs = range(6)
    elif any(G.has_edge(u,v) for u in E[i] for v in E[j]):
        cs = range(2,6)
    else:
        continue
    F.extend([-x(i,h),-x(j,h)] for h in cs)
top = 6*len(E)
def fresh():
    global top
    top += 1
    return top
inc = {}
for r,v in flags:
    for h in range(6):
        z = inc[r,v,h] = fresh()
        js = [x(ei(v,w),h) for w in G[v] if w!=r]
        F.append([-z]+js)
        F.extend([-j,z] for j in js)
demand = {}
for key, members in orbits.items():
    alts = []
    for r,c in members:
        a,b = sorted(set(G[r])-{c})
        for o in range(2):
            for alpha,beta in permutations(range(2,6),2):
                t = fresh()
                alts.append(t)
                F.extend([-t,inc[r,v,h]] for v,h in (
                    (a,o),(a,alpha),(b,o),(b,beta),(c,alpha),(c,beta)))
    demand[key] = fresh()
    F.append([-demand[key]]+alts)

missing = set(keys)
library = []
with Minisat22(bootstrap_with=F) as s:
    while missing:
        first = min(missing)
        chosen = [demand[first]]
        if not s.solve(assumptions=chosen):
            print("intact-parent shortcut unavailable at",first,
                  "; does not invalidate the local witnesses",flush=True)
            break
        model = s.get_model()
        for k in sorted(missing-{first}):
            s.conf_budget(1800)
            if s.solve_limited(assumptions=chosen+[demand[k]]) is True:
                chosen.append(demand[k])
                model = s.get_model()
        pos = set(v for v in model if v>0)
        digits = tuple(next(h for h in range(6) if x(i,h) in pos) for i in range(len(E)))
        direct = hits(digits)
        covered = {orbkey(*p) for p in direct}
        assert first in covered and set(chosen) <= {demand[k] for k in covered}
        library.append(digits)
        print("word","".join(map(str,digits)),"new orbit reps",sorted(missing & covered),flush=True)
        missing -= covered
print("uncovered orbit reps",sorted(missing),flush=True)

if not missing:
    # Independent verifier: pull each word through every automorphism.
    # Check its exact port sets in the target vertex labels, not just orbit counts.
    witnessed = set()
    for digits in library:
        for g in autos:
            cols = {tuple(sorted((g[u],g[v]))):d for (u,v),d in zip(E,digits)}
            check(G,cols)
            for r in G:
                for a,b,c in permutations(sorted(G[r])):
                    if (r,a,b,c) in witnessed:
                        continue
                    A,B,C = [{cols[tuple(sorted((v,w)))] for w in G[v] if w!=r}
                             for v in (a,b,c)]
                    for o in (0,1):
                        for alpha,beta in permutations(range(2,6),2):
                            if (A,B,C) == ({o,alpha},{o,beta},{alpha,beta}):
                                witnessed.add((r,a,b,c))
    assert len(witnessed)==264
    print("verified seed T choices",len(witnessed),"with",len(library),"full-parent words")
```
