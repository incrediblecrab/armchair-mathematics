```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def haspath(A, k):
    def extend(v, available, remaining):
        if remaining == 1:
            return True
        return any(extend(w, available & ~A[v], remaining - 1)
                   for w in bits(A[v] & available))
    allv = (1 << len(A)) - 1
    return any(extend(v, allv ^ (1 << v), k) for v in range(len(A)))

def attach(core, traces, edges=()):
    A = list(core) + [0] * len(traces)
    for i, t in enumerate(traces, 5):
        A[i] = t
        for d in bits(t):
            A[d] |= 1 << i
    for i, j in edges:
        A[5+i] |= 1 << (5+j)
        A[5+j] |= 1 << (5+i)
    return A

def copmoves(A, placements):
    idx = {c:i for i,c in enumerate(placements)}
    closed = [tuple(bits(m | (1 << i))) for i,m in enumerate(A)]
    return [sorted({idx[t] for p in product(*(closed[v] for v in c))
                    if (t := tuple(sorted(p))) in idx}) for c in placements]

def game(A, placements, moves):
    # At the start of a cop turn an adjacent robber is lost, even if outside D.
    closed = [m | (1 << i) for i,m in enumerate(A)]
    allv = (1 << len(A)) - 1
    safe = []
    for c in placements:
        s = allv
        for v in c:
            s &= ~closed[v]
        safe.append(s)
    while True:
        if not all(safe):
            return False, sum(x.bit_count() for x in safe)
        pre = {}
        for s in set(safe):
            q = 0
            for v in bits(s):
                q |= closed[v]
            pre[s] = q
        new = []
        for i, dest in enumerate(moves):
            s = safe[i]
            for j in dest:
                s &= pre[safe[j]]
                if not s:
                    break
            new.append(s)
        if new == safe:
            return True, sum(x.bit_count() for x in safe)
        safe = new

def gamma_connected(A):
    allv = (1 << len(A)) - 1
    for size in range(1,6):
        for c in combinations(range(len(A)), size):
            mask = sum(1 << v for v in c)
            seen = mask & -mask
            while True:
                n = seen
                for v in bits(seen):
                    n |= A[v] & mask
                if n == seen:
                    break
                seen = n
            if seen != mask:
                continue
            for v in c:
                mask |= A[v]
            if mask == allv:
                return size
    raise AssertionError("D must dominate")

def copnumber_upto3(A):
    for k in (1,2,3):
        places = list(combinations_with_replacement(range(len(A)), k))
        # A dominating opening is already an exact upper certificate.
        if any(all(any(v == r or A[v] >> r & 1 for v in c)
                   for r in range(len(A))) for c in places):
            return k
        if not game(A, places, copmoves(A, places))[0]:
            return k
    return 4  # means >3; P6-freeness supplies the upper bound separately

places = list(combinations(range(5), 3))
cores = []
for ix, G in enumerate(nx.graph_atlas_g()):
    if len(G) == 5 and nx.is_connected(G):
        A = [sum(1 << j for j in G[i]) for i in range(5)]
        cores.append((haspath(A,4), ix, G, A))
grand = Counter()
print("atlas cog private abstract(edges,alive,states) scaffold(raw,orbits,P6free,gamma_c5,restricted_evasion,c1,c2,c3,gt3)", flush=True)
for p4, ix, G, core in sorted(cores, key=lambda x:x[:2]):
    moves = copmoves(core, places)
    priv = [v for v in range(5) if v not in set(nx.articulation_points(G))]
    types = [t for t in range(1,32) if t.bit_count() <= 2
             and not haspath(attach(core,[t]),6)]
    links = [(i,j) for i,j in combinations(range(len(types)),2)
             if not haspath(attach(core,[types[i],types[j]],[(0,1)]),6)]
    abstract = game(attach(core,types,links), places, moves)
    pairs = list(combinations(range(len(priv)),2))
    pidx = {p:i for i,p in enumerate(pairs)}
    autos = nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()
    maps = {tuple(pidx[tuple(sorted((priv.index(a[priv[i]]),priv.index(a[priv[j]]))))]
                  for i,j in pairs) for a in autos}
    todo = set(range(1 << len(pairs)))
    ct = Counter()
    while todo:
        m = min(todo)
        todo.difference_update(sum(1 << a[j] for j in bits(m)) for a in maps)
        ct['orb'] += 1
        A = attach(core,[1 << d for d in priv],[pairs[j] for j in bits(m)])
        if haspath(A,6):
            continue
        ct['free'] += 1
        ct['cd5'] += gamma_connected(A) == 5
        ct['ev'] += game(A,places,moves)[0]
        c = copnumber_upto3(A)
        ct[c] += 1
        if c > 3:
            print("RECHECK", ix, priv, m, A, flush=True)
    grand.update(ct)
    print(ix, int(not p4), len(priv), (len(links),*abstract),
          (1 << len(pairs), *(ct[k] for k in ('orb','free','cd5','ev',1,2,3,4))),
          flush=True)
print("totals", dict(grand))
```
