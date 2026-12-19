```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd, comb, prod
import networkx as nx

def primitive(row):
    d = 0
    for x in row:
        d = gcd(d, x)
    if not d:
        return tuple(row)
    if next(x for x in row if x) < 0:
        d = -d
    return tuple(x // d for x in row)

def insert(basis, row):
    row = primitive(row)
    for i, a in sorted(basis.items()):
        if row[i]:
            x, y = a[i], row[i]
            row = primitive([x*b-y*c for b,c in zip(row,a)])
    pivot = next((i for i,x in enumerate(row) if x), None)
    if pivot is not None:
        basis[pivot] = row
    return pivot is not None

def rank_test(m, missing, placements):
    # A placement is (mark, list of complements of its target cliques).
    # Coordinates are evaluations on v_a ^ v_b for 0 <= a < b < m.
    coords = list(combinations(range(m), 2))
    @lru_cache(None)
    def value(T, pair):
        a,b = pair
        return (b-a)*prod((a-z)*(b-z) for z in T)
    @lru_cache(None)
    def row(T):
        assert len(T) == m-2 and len(set(T)) == m-2
        return tuple(value(T, p) for p in coords)
    all_basis, first_basis, seen = {}, {}, set()
    for mark, outs in placements:
        z = [value(T,mark) for T in outs]
        i = next(i for i,v in enumerate(z) if v)
        assert all(value(T,e) == 0 for T in outs for e in missing if e != mark)
        for j in range(len(outs)):
            if j != i:
                kernel = [z[i]*a-z[j]*b for a,b in zip(row(outs[j]),row(outs[i]))]
                insert(all_basis,kernel)
                if mark not in seen:
                    insert(first_basis,kernel)
        seen.add(mark)
    assert seen == set(missing)
    assert len(missing)+len(all_basis) <= comb(m,2)
    return len(first_basis),len(all_basis)

# k=3: H = K_{s+3} minus one edge. In F=complement(G), every deletion
# of o=m-3 vertices must leave >=2 edges. Each mark needs one such
# deletion leaving exactly two edges, one the mark. Its two cliques
# omit the two respective endpoints of the OTHER edge from that copy.
def repair_data(g,m):
    n = max(m+4,len(g))
    edges = sorted(tuple(sorted(e)) for e in g.edges())
    incident = [0]*n
    for i,(a,b) in enumerate(edges):
        incident[a] |= 1<<i
        incident[b] |= 1<<i
    full = (1<<len(edges))-1
    covered = 0
    witnesses = []
    for O in combinations(range(n),m-3):
        live = full
        for a in O:
            live &= ~incident[a]
        count = live.bit_count()
        if count < 2:
            return None
        if count == 2:
            covered |= live
            i = (live & -live).bit_length()-1
            j = live.bit_length()-1
            for mark,other in ((i,j),(j,i)):
                outs = [tuple(sorted(O+(a,))) for a in edges[other]]
                witnesses.append((edges[mark],outs))
    return (edges,witnesses) if covered == full else None

# Enumerate cores for ALL s>=4. Anchor one repair: outside its o
# deleted vertices only two edges survive (adjacent or disjoint).
# All further nonisolates there have a nonempty neighborhood in O.
# Each F-degree is <=m-1 by a repaired clique through an incident mark.
def cores(m):
    o = m-3
    for base in ([(0,1),(0,2)],[(0,1),(2,3)]):
        h = 1+max(max(e) for e in base)
        O = tuple(range(h,h+o))
        oo = list(combinations(O,2))
        for om in range(1<<len(oo)):
            e0 = base+[e for i,e in enumerate(oo) if om>>i&1]
            for conn in product(range(1<<o),repeat=h):
                e1 = e0+[(a,b) for a,mask in enumerate(conn)
                              for i,b in enumerate(O) if mask>>i&1]
                deg = Counter(v for e in e1 for v in e)
                if max(deg.values()) > m-1:
                    continue
                def extend(mask, edge_list, nxt, room):
                    if mask == 1<<o:
                        g = nx.Graph()
                        g.add_edges_from(edge_list)
                        yield nx.convert_node_labels_to_integers(g,ordering="sorted")
                        return
                    ids = [i for i in range(o) if mask>>i&1]
                    for q in range(1+min(room[i] for i in ids)):
                        new = [(nxt+j,O[i]) for j in range(q) for i in ids]
                        yield from extend(mask+1,edge_list+new,nxt+q,
                                          [x-q if i in ids else x for i,x in enumerate(room)])
                yield from extend(1,e1,h+o,[m-1-deg[b] for b in O])

for m in (3,4,5):
    iso = defaultdict(list)
    hist = Counter()
    examples = {}
    for g in cores(m):
        data = repair_data(g,m)
        if data is None:
            continue
        key = tuple(sorted(d for _,d in g.degree()))
        if any(nx.is_isomorphic(g,h) for h in iso[key]):
            continue
        iso[key].append(g)
        edges,placements = data
        rfirst,rall = rank_test(m,edges,placements)
        hist[len(edges),rfirst,rall] += 1
        if rall < m//2 or rfirst < m//2:
            examples.setdefault((rfirst,rall),edges)
    print("k=3 m=",m,"target rank",m//2,"distinct saturated cores",sum(hist.values()))
    print("  (D,rank first witness per mark,rank all witnesses): multiplicity",
          sorted(hist.items()))
    print("  representative low-rank cases (F edges):",examples,flush=True)
```
