```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache

# First branches: a minimum dominating biclique on four vertices, with
# a triangle entirely on its vertices. Its induced graph is K4 or K4-e.
# Since no triple dominates, each biclique vertex has a private neighbor.
# Vertices 0..3 form the biclique; vertex 4+i is private to i.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def edge(G, i, j):
    return (G[i] >> j) & 1

def add(G, m):
    n = len(G)
    return tuple(g | (((m >> i) & 1) << n) for i, g in enumerate(G)) + (m,)

def has_p6(G):
    def dfs(x, avail, left):
        if not left:
            return True
        return any(dfs(y, avail & ~G[x], left-1) for y in bits(avail & G[x]))
    full = (1 << len(G)) - 1
    return any(dfs(x, full ^ (1 << x), 5) for x in range(len(G)))

# Forbidden incidence masks when a P6 has one or two fresh vertices.
# In the two-vertex table the two fresh vertices are required to be joined.
def patterns(k):
    d = {}
    for p in permutations(range(6)):
        adj = [[0]*6 for _ in range(6)]
        for i,j in zip(p,p[1:]):
            adj[i][j] = adj[j][i] = 1
        if k == 4 and not adj[4][5]:
            continue
        key = sum(adj[i][j] << h for h,(i,j) in enumerate(combinations(range(k),2)))
        ms = tuple(sum(adj[i][j] << i for i in range(k)) for j in range(k,6))
        d.setdefault(key,set()).add(ms)
    return d

one, two = patterns(5), patterns(4)

def induced_key(G, sub):
    return sum(edge(G,i,j) << h for h,(i,j) in enumerate(combinations(sub,2)))

@lru_cache(None)
def classes(n,sub):
    out = [0]*(1 << len(sub))
    for m in range(1 << n):
        s = sum(((m >> j) & 1) << i for i,j in enumerate(sub))
        out[s] |= 1 << m
    return out

def domain(G):
    n = len(G)
    # A fresh vertex must be dominated by the marked biclique.
    T = sum(1 << m for m in range(1 << n) if m & 15)
    for sub in combinations(range(n),5):
        c = classes(n,sub)
        for (u,) in one.get(induced_key(G,sub),()):
            T &= ~c[u]
    E = {t:T for t in bits(T)}
    for sub in combinations(range(n),4):
        c = classes(n,sub)
        for u,w in two.get(induced_key(G,sub),()):
            for t in bits(c[u] & T):
                E[t] &= ~c[w]
    return T,E

pairs = list(combinations(range(4),2))
def image(h, p):
    return sum(((h >> i) & 1) << pairs.index(tuple(sorted((p[x],p[y]))))
               for i,(x,y) in enumerate(pairs))

def seed(B,h):
    G = ()
    for i in range(4):
        G = add(G,sum(1 << j for j in range(i) if B & (1 << pairs.index((j,i)))))
    for i in range(4):
        G = add(G,(1 << i) | sum(1 << (4+j) for j in range(i)
                                    if h & (1 << pairs.index((j,i)))))
    return G

for name,B in [('diamond',62),('K4',63)]:
    group = [p for p in permutations(range(4)) if image(B,p)==B]
    totals, distances, pending = Counter(), Counter(), []
    examples = {}
    for h in range(64):
        if h != min(image(h,p) for p in group):
            continue
        totals['inequivalent'] += 1
        G = seed(B,h)
        if has_p6(G):
            totals['seed contains P6'] += 1
            continue
        T,E = domain(G)
        n = len(G)
        mask = [T & classes(n,(i,))[1] for i in range(n)]
        failures, unresolved = [], []
        for v in range(n):
            for x in range(n):
                if x == v or edge(G,v,x):
                    continue
                for a in range(n):
                    if a != x and not edge(G,a,x):
                        # Substitute a C4 for x, retaining x as a rim vertex.
                        # P6 is prime, so substitution here preserves P6-freeness.
                        distances[0] += 1
                        continue
                    safe = T & ~mask[v]
                    target = safe & ~mask[a]
                    frontier = safe & mask[x]
                    seen = frontier
                    for dist in range(1,5):
                        if frontier & target:
                            break
                        nxt = 0
                        for t in bits(frontier):
                            nxt |= E[t]
                        frontier = nxt & safe & ~seen
                        seen |= frontier
                    else:
                        failures.append((v,x,a))
                        continue
                    # Distances 1 and 2 are exact: every edge in E is jointly
                    # realizable with the entire seed. Substitute a C4 at the
                    # fresh endpoint. Distances 3 and 4 need joint verification.
                    distances[dist] += 1
                    if dist > 2:
                        unresolved.append((v,x,a,dist))
        if failures:
            totals['closed: unreachable even in relaxation'] += 1
            examples.setdefault('closed',(h,failures[0]))
        elif unresolved:
            totals['needs longer-path joint check'] += 1
            pending.append((h,unresolved))
        else:
            totals['every obligation individually has an exact extension'] += 1
            examples.setdefault('survives',(h,G))
    print(name, dict(totals), 'reachable distance histogram',dict(sorted(distances.items())))
    print('examples',examples,'long-path cases',pending[:2])
``
