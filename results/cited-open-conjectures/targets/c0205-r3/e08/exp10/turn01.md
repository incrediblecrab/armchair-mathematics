```python
from itertools import combinations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

def setup(G):
    E = sorted(tuple(sorted(e)) for e in G.edges())
    assert len(E) == 18 and all(d == 3 for _, d in G.degree())
    tri = [sum(1 << i for i, e in enumerate(E) if x in e) for x in G]
    adj = [sum(1 << j for j, f in enumerate(E) if i != j and set(e) & set(f))
           for i, e in enumerate(E)]
    return E, tri, adj

def shores(parts, live):
    comp = []
    for p in parts:
        p &= live
        if not p:
            continue
        other = []
        for c in comp:
            if c & p:
                p |= c
            else:
                other.append(c)
        comp = other + [p]
    assert sum(comp) == live
    unions = [0]
    for c in comp:
        unions += [x | c for x in unions]
    return (u for u in unions if u and u != live)

def pools(G):
    E, tri, adj = setup(G)
    n = len(E)
    full = (1 << n) - 1
    singles = [1 << i for i in range(n)]
    sep3, route2 = [], []
    for k in (2, 3):
        for deleted in combinations(range(n), k):
            s = sum(1 << i for i in deleted)
            live = full ^ s
            # A full triangle cannot be split by a cut whose crossing arcs
            # have distinct tails and distinct heads.
            parts = tri if k == 3 else [p for p in tri if not p & s] + singles
            for u in shores(parts, live):
                w = live ^ u
                if k == 3:
                    assert not any(adj[i] & w for i in bits(u))
                    sep3.append((u,s,w))
                else:
                    f = tuple((i,j) for i in bits(u) for j in bits(adj[i] & w))
                    if (len(f) <= 5 and len({i for i,j in f}) == len(f)
                            and len({j for i,j in f}) == len(f)):
                        route2.append((u,s,w,f))
    return sep3, route2

def colors(G):
    E, tri, adj = setup(G)
    index = {e:i for i,e in enumerate(E)}
    autos = [tuple(index[tuple(sorted((p[x],p[y])))] for x,y in E)
             for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    full = (1 << len(E)) - 1
    seen, reps = set(), []
    labelled = Counter()
    for a0 in combinations(range(len(E)), 9):
        a = sum(1 << i for i in a0)
        q0 = sum((adj[i] & (full ^ a)).bit_count() for i in a0)
        if q0 > 10 or q0 < 3:
            continue
        labelled[q0] += 1
        if a in seen:
            continue
        reps.append((a,q0))
        for p in autos:
            t = sum(1 << p[i] for i in a0)
            seen.update((t,full ^ t))  # complement together with arc reversal
    return reps, labelled, len(autos)

bases = []
for name,G in [('g6',nx.from_graph6_bytes(b'KHaKAD@CH_`o')),
               ('prism',nx.circular_ladder_graph(6))]:
    if any(nx.is_isomorphic(G,H) for _,H in bases):
        print(name, 'isomorphic to earlier base')
        continue
    bases.append((name,G))
    E,tri,adj = setup(G)
    reps,labelled,na = colors(G)
    s3,r2 = pools(G)
    print(name,'line vertex IDs:',E)
    print('automorphisms',na,'labelled bisections by original A->B count',
          sorted(labelled.items()),'orbits up to reversal',sorted(Counter(q for a,q in reps).items()))
    print('oriented zero-base-crossing cuts with z present, three old deletions:',
          len(s3), 'by tail-shore size', sorted(Counter(u.bit_count() for u,s,w in s3).items()))
    print('oriented cuts with z deleted, two old deletions, all base crossings routable:',
          len(r2),'by required base arc count',sorted(Counter(len(f) for u,s,w,f in r2).items()))
    print('distinct required base arc sets',
          sorted(Counter(map(len,{frozenset(f) for u,s,w,f in r2})).items()))
```
