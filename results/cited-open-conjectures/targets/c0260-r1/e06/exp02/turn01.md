```python
from collections import Counter, deque
from itertools import combinations, permutations
import networkx as nx

H = [(0,4),(0,5),(0,6),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6)]
port = H + [(6,7),(7,8),(7,9)]  # bridge, then the two other hub edges
seeds = {(2,4): "2011030145", (1,7): "1023040567"}

def conflicts(edges):
    L = nx.Graph()
    L.add_nodes_from(range(len(edges)))
    at = {}
    for i, e in enumerate(edges):
        for v in e:
            at.setdefault(v, []).append(i)
    for ids in at.values():
        L.add_edges_from(combinations(ids, 2))
    return [(i,k,d) for i,ds in nx.all_pairs_shortest_path_length(L, cutoff=2)
            for k,d in ds.items() if i < k]

def valid(word, pairs, j):
    return all(word[i] < 0 or word[i] != word[k] or d > 1 + (word[i] >= j)
               for i,k,d in pairs)

local = conflicts(port)
inside = [(i,k,d) for i,k,d in local if k < 10]
caps = []
for radius in (1,2):
    forbidden = [(1 << i) | (1 << k) for i,k,d in inside if d <= radius]
    caps.append(max(m.bit_count() for m in range(1 << 10)
                    if all(m & f != f for f in forbidden)))
print("H distance histogram:", sorted(Counter(d for _,_,d in inside).items()),
      "ordinary/induced capacities:", caps)
assert caps == [3,1]

tables = {}
for (j,h), digits in seeds.items():
    seed = tuple(map(int, digits))
    assert valid(seed, inside, j) and 3*j+h == 10
    # Group type-preserving permutations by the colors they forbid on each
    # exterior edge. All distances come from the line graph of the port.
    profiles = {}
    for a in permutations(range(j)):
        for b in permutations(range(j,j+h)):
            perm = a+b
            w = tuple(perm[c] for c in seed)
            profile = tuple(frozenset(w[i] for i,k,d in local
                                      if i < 10 and k == out and d <= 1+(w[i] >= j))
                            for out in (10,11,12))
            profiles.setdefault(profile, w)
    table = {}
    triples = list(permutations(range(j+h), 3))
    for triple in triples:
        for forbidden,w in profiles.items():
            if all(c not in f for c,f in zip(triple, forbidden)):
                assert valid(w+triple, local, j)
                table[triple] = w
                break
    print((j,h), "ordered hub triples extended:", len(table), "/", len(triples),
          "; using skeleton colors 0..4:", sum(max(q)<5 for q in table), "/ 60")
    assert len(table) == len(triples)
    tables[j,h] = table

def edge(u,v):
    return (min(u,v), max(u,v))

def check_core(T):
    a = len(T)
    t = a+2
    S = T.copy()
    lobes = []
    for u in sorted(T):
        for _ in range(3-T.degree(u)):
            offset = a+7*len(lobes)
            root = offset+6
            lobes.append((u,root,offset))
            S.add_edge(u,root)
    assert len(lobes) == t
    # Strong-color the tree of stubs, reserving the last induced color.
    sc = {}
    todo = deque([(0,None)])
    while todo:
        u,parent = todo.popleft()
        used = set() if parent is None else {sc[edge(parent,v)] for v in S[parent]}
        available = iter(sorted(set(range(5))-used))
        for v in sorted(S[u]):
            if v != parent:
                sc[edge(u,v)] = next(available)
                todo.append((v,u))
    skeleton = sorted(sc)
    assert valid(tuple(sc[e] for e in skeleton), conflicts(skeleton), 0)
    edges = skeleton + [(o+x,o+y) for _,_,o in lobes for x,y in H]
    G = nx.Graph(edges)
    assert len(G) == 8*t-2 and len(edges) == G.number_of_edges() == 12*t-3
    assert nx.is_connected(G) and all(d == 3 for _,d in G.degree())
    pairs = conflicts(edges)
    for (j,h),table in tables.items():
        words = []
        for u,r,_ in lobes:
            ext = (sc[edge(u,r)],) + tuple(sc[edge(u,v)] for v in sorted(S[u]) if v != r)
            words.append(table[ext])
        w = tuple(sc[e] for e in skeleton) + sum(words, ())
        erase = j+h-1
        reduced = tuple(-1 if c == erase else c for c in w)
        assert valid(w, pairs, j) and valid(reduced, pairs, j)
        assert all(q.count(erase) == 1 for q in words)
        assert sum(c >= 0 for c in reduced) == 11*t-3
        if t == 3:
            print("t=3", (j,h), "skeleton | successive H words:",
                  "".join(map(str,w[:3])), "|", *("".join(map(str,q)) for q in words),
                  "; full/reduced:", len(w), len(w)-reduced.count(-1))

counts = {}
for a in range(1,11):
    cores = [nx.empty_graph(1)] if a == 1 else nx.nonisomorphic_trees(a)
    counts[a+2] = 0
    for T in cores:
        if max(dict(T.degree()).values()) <= 3:
            check_core(T)
            counts[a+2] += 1
print("Nonisomorphic cores checked with both palettes, by t:", counts)
```
