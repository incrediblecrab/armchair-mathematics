```python
from itertools import combinations
from functools import cache
from collections import Counter
import networkx as nx

bits = "000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111101010010001111111111000101111111111101011110111110000000111111000111111111000011111110111111111001111111000011110001111001010010101010000000"
W = tuple(range(1, 23))
red = {e for e, bit in zip(combinations(W, 2), bits, strict=True) if bit == "1"}

@cache
def half(V):
    P = [None, {(a, a): (a,) for a in V}]
    for t in range(2, 9):
        nxt = {}
        for (a, b), path in P[-1].items():
            for d in V:
                if (b, d) in red:
                    nxt.setdefault((a, d), path + (d,))
        P.append(nxt)
    # AP6 on a<b<c<d<e<f has edges af,bf,be,ce,cd.
    # Split 5+1: fix the blue tail b-e-c-d in the left half.
    # Split 1+5: additionally require b-f blue in the right half.
    tail4, tail5 = {}, {}
    for b, c, d, e in combinations(V, 4):
        if not red.isdisjoint(((b,e), (c,e), (c,d))):
            continue
        tail4.setdefault(b, (b,c,d,e))
        for f in V:
            if f > e and (b,f) not in red:
                tail5.setdefault(f, (b,c,d,e,f))
    return P, tail4, tail5

def right(path):
    return tuple(i + 22 for i in path)

def var(i, j):
    return (i-1)*22 + j  # positive = blue, j is local to the right half

def proof(L, H):
    PL, tail4, _ = half(L)
    PH, _, tail5 = half(H)
    G = nx.DiGraph()
    reasons = {}
    def clause(x, y, vertices):
        for u, v in ((-x,y), (-y,x)):
            if (u,v) not in reasons:
                reasons[u,v] = vertices
                G.add_edge(u,v)

    for t in range(1,9):
        for (a,b), lp in PL[t].items():
            for (c,d), hp in PH[9-t].items():
                clause(var(b,c), var(a,d), lp + right(hp))
    for f, tail in tail5.items():
        for a in L:
            z = -var(a,f)
            clause(z, z, (a,) + right(tail))
    for b, tail in tail4.items():
        for a in L:
            if a >= b:
                continue
            for f in H:
                clause(-var(a,f), -var(b,f), (a,) + tail + (f+22,))

    # Prefer the smallest possible direct contradiction: a red exclusion
    # whose two crossing edges are both forced red by single-crossing AP6s.
    candidates = []
    for (u,v), seq in reasons.items():
        if u < 0 < v and (-u,u) in reasons and (v,-v) in reasons:
            candidates.append(tuple(sorted({seq, reasons[-u,u], reasons[v,-v]})))
    if candidates:
        return min(candidates, key=lambda p: (len(set().union(*p)), p))

    for component in nx.strongly_connected_components(G):
        xs = sorted(x for x in component if x > 0 and -x in component)
        if xs:
            x = xs[0]
            paths = [nx.shortest_path(G,x,-x), nx.shortest_path(G,-x,x)]
            return tuple(sorted({reasons[u,v] for p in paths for u,v in zip(p,p[1:])}))
    return None

def check(cert):
    # Independently reconstruct each clause from the actual ordered tuple.
    implications = nx.DiGraph()
    for seq in cert:
        assert tuple(sorted(set(seq))) == seq
        if len(seq) == 9:
            is_red = True
            edges = list(zip(seq, seq[1:])) + [(seq[0],seq[-1])]
        else:
            assert len(seq) == 6
            is_red = False
            a,b,c,d,e,f = seq
            edges = [(a,f),(b,f),(b,e),(c,e),(c,d)]
        lits = []
        for i,j in edges:
            if i <= 22 < j:
                x = var(i, j-22)
                lits.append(x if is_red else -x)
            else:
                edge = (i,j) if j <= 22 else (i-22,j-22)
                assert (edge in red) == is_red
        assert 1 <= len(lits) <= 2
        x,y = lits[0],lits[-1]
        implications.add_edges_from([(-x,y),(-y,x)])
    assert any(any(-x in s for x in s) for s in nx.strongly_connected_components(implications))

certs, unresolved = set(), []
for deleted in range(1,45):
    # Keep original coordinates: L1..L22 = 1..22, R1..R22 = 23..44.
    L = tuple(i for i in W if i != deleted)
    H = tuple(i for i in W if i+22 != deleted)
    c = proof(L,H)
    if c is None:
        unresolved.append(deleted)
    else:
        check(c)
        assert all(deleted not in seq for seq in c)
        certs.add(c)

print("Not excluded by red conflicts + one/two-crossing blue clauses:", unresolved)
print("Distinct proofs by tuple count:", sorted(Counter(map(len,certs)).items()))
remain = set(range(1,45)) - set(unresolved)
while remain:
    def covers(c):
        return remain.difference(*c)
    c = min(certs, key=lambda c: (-len(covers(c)), len(c), c))
    covered = sorted(covers(c))
    assert covered
    print("Covers deleted labels:", covered, "with forbidden ordered tuples:", c)
    remain.difference_update(covered)
prior = {2,19,21,24,41,43}
print("Unresolved after combining with turn 1:", sorted(prior.intersection(unresolved)))
```
