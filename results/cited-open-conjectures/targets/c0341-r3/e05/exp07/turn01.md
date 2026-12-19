```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from time import monotonic
import networkx as nx

def build(d, seed):
    rng = Random(seed)
    F = [tuple(range(9)), tuple(reversed(range(9)))]
    moves = []
    for h in range(1, d):
        n = 7*h + 2
        occurrences = [[] for _ in range(n)]
        for f, face in enumerate(F):
            for i, v in enumerate(face):
                occurrences[v].append((f, i))
        ys = [v for v in range(n) if len(occurrences[v]) == 2]
        if seed % 4 == 0 and h > 1:
            ys = [v for v in ys if v >= n-6]
        elif seed % 4 == 1:
            def fresh(v):
                f, i = occurrences[v][0]
                return sum(len(occurrences[F[f][(i+j)%9]]) == 2 for j in (-1, 1))
            best = max(map(fresh, ys))
            ys = [v for v in ys if fresh(v) == best]
        y = rng.choice(ys)
        f, i = rng.choice(occurrences[y])
        face = F[f]
        u, v = face[i-1], face[(i+1)%9]
        F[f] = face[:i] + (n,) + face[i+1:]
        path = (y,) + tuple(range(n+1, n+7)) + (n,)
        F.extend([(u,) + path, (v,) + path[::-1]])
        moves.append((y, f))
    adj = [0]*(7*d+2)
    half = {}
    for f, face in enumerate(F):
        for i, u in enumerate(face):
            v = face[(i+1)%9]
            assert (u,v) not in half
            half[u,v] = (f,i)
            adj[u] |= 1 << v
    cavities = []
    for (u,v),(f,i) in half.items():
        g,j = half[v,u]
        if f >= g:
            continue
        p = F[f][i+1:] + F[f][:i+1]
        q = F[g][j+1:] + F[g][:j+1]
        rim = p + q[1:-1]
        if len(set(rim)) == 16:
            cavities.append((u,v,rim))
    return adj, cavities, moves

def vertices(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def mis(adj):
    @lru_cache(None)
    def alpha(s):
        if not s:
            return 0
        deg, pivot = -1, -1
        for v in vertices(s):
            t = (s & adj[v]).bit_count()
            if t <= 1:
                return 1 + alpha(s & ~((1<<v) | adj[v]))
            if t > deg:
                deg, pivot = t, v
        component = front = s & -s
        while front:
            t = 0
            for v in vertices(front):
                t |= adj[v]
            front = t & s & ~component
            component |= front
        if component != s:
            return alpha(component) + alpha(s ^ component)
        if deg == 2:
            return s.bit_count()//2
        rest = s ^ (1<<pivot)
        return max(alpha(rest), 1+alpha(rest & ~adj[pivot]))
    return alpha

def walks(adj, x, steps):
    s = 1 << x
    for _ in range(steps):
        t = 0
        for v in vertices(s):
            t |= adj[v]
        s = t
    return s

def odd_girth(adj):
    for g in range(3, len(adj)+1, 2):
        if any(walks(adj,u,g) & (1<<u) for u in range(len(adj))):
            return g
    return None

def toggle(adj,u,v):
    adj[u] ^= 1<<v
    adj[v] ^= 1<<u

def omitted(adj):
    branch = [v for v,a in enumerate(adj) if a.bit_count() != 2]
    n = len(branch)
    if n in (13,14):
        return True  # Conservatively omit even the unidentified selected cores.
    if n > 9 and not (n == 12 and all(adj[v].bit_count()==5 for v in branch)):
        return False
    H = nx.Graph()
    H.add_nodes_from(branch)
    seen = set()
    for u in branch:
        for v in vertices(adj[u]):
            if (u,v) in seen:
                continue
            p,w = u,v
            seen.update(((p,w),(w,p)))
            while w not in H:
                z, = vertices(adj[w] & ~(1<<p))
                p,w = w,z
                seen.update(((p,w),(w,p)))
            if w == u or H.has_edge(u,w):
                return False
            H.add_edge(u,w)
    if n <= 9:
        return nx.is_biconnected(H) and min(dict(H.degree()).values()) >= 3
    return nx.is_isomorphic(H,nx.icosahedral_graph())

def trace_table(adj, rim, alpha):
    interior = ((1<<len(adj))-1) ^ sum(1<<u for u in rim)
    values = {}
    def visit(i, mask, forbidden):
        if i == 16:
            values[mask] = mask.bit_count() + alpha(interior & ~forbidden)
            return
        visit(i+1, mask, forbidden)
        u = rim[i]
        if not (forbidden >> u) & 1:
            visit(i+1, mask | (1<<i), forbidden | adj[u])
    visit(0,0,0)
    return values

def hit_search(adj, rim, chords, masks):
    pairs = [(1<<i)|(1<<j) for i,j in chords]
    constraints = {sum(1<<h for h,p in enumerate(pairs) if m&p == p) for m in masks}
    if 0 in constraints:
        return "fixed", None
    minimal = []
    for c in sorted(constraints,key=int.bit_count):
        if not any(t&c == t for t in minimal):
            minimal.append(c)
    compatible = []
    for i,j in chords:
        compatible.append(sum(1<<h for h,(a,b) in enumerate(chords)
                              if not (i<a<j<b or a<i<b<j)))
    excluded_leaf = False
    def search(cons, avail, chosen):
        nonlocal excluded_leaf
        if not cons:
            if omitted(adj):
                # Supersets cannot restore a lost independent set. If this
                # leaf matters, report it as unresolved rather than exclude it.
                excluded_leaf = True
                return None
            return chosen
        opts = min((c & avail for c in cons), key=int.bit_count)
        for h in vertices(opts):
            bit = 1<<h
            avail &= ~bit
            i,j = chords[h]
            u,v = rim[i],rim[j]
            if walks(adj,u,6) & (1<<v):
                continue
            toggle(adj,u,v)
            sol = search([c for c in cons if not c&bit], avail & compatible[h], chosen+[h])
            toggle(adj,u,v)
            if sol is not None:
                return sol
        return None
    sol = search(minimal,(1<<len(chords))-1,[])
    return ("hit" if sol is not None else "withheld" if excluded_leaf else "incompatible",
            None if sol is None else [chords[h] for h in sol])

def run(d, seed, stats):
    orig, cavities, moves = build(d,seed)
    full = (1<<len(orig))-1
    alpha = mis(tuple(orig))
    base = 3*d+1
    assert alpha(full) == base
    stats["hosts"] += 1
    for u,v,rim in cavities:
        adj = orig.copy()
        toggle(adj,u,v)
        T = trace_table(adj,rim,alpha)
        stats["cavities"] += 1
        delta = max(T.values())-base
        assert delta in (0,1)
        stats["deletion_gain_"+str(delta)] += 1
        good = [m for m,x in T.items() if x>=base]
        chord,diam = [],[]
        for i,a in enumerate(rim):
            even6 = walks(adj,a,6)
            for j in range(i+2,16):
                b = rim[j]
                if (adj[a] | even6) & (1<<b):
                    continue
                if (j-i)%2:
                    chord.append((i,j))
                elif j-i == 8 and {a,b} != {u,v}:
                    diam.append((i,j))
        if max(T.get(0x5555,-1),T.get(0xaaaa,-1)) >= base:
            stats["alternating_survivor"] += 1
        else:
            status, sol = hit_search(adj,rim,chord,good)
            stats["opposite_"+status] += 1
            if sol is not None:
                for i,j in sol:
                    toggle(adj,rim[i],rim[j])
                A = mis(tuple(adj))(full)
                assert A < base
                print("CANDIDATE",d,seed,moves,"delete",(u,v),"add",
                      [(rim[i],rim[j]) for i,j in sol],"n,A,og",len(adj),A,odd_girth(adj),flush=True)
                return True
        for i,j in diam:
            a,b = rim[i],rim[j]
            toggle(adj,a,b)
            if omitted(adj):
                stats["diam_withheld"] += 1
            else:
                p = (1<<i)|(1<<j)
                A = max(x for m,x in T.items() if m&p != p)
                stats["diam_delta_"+str(A-base)] += 1
                if A < base:
                    assert mis(tuple(adj))(full) == A
                    print("CANDIDATE",d,seed,moves,"delete",(u,v),"add",(a,b),
                          "n,A,og",len(adj),A,odd_girth(adj),flush=True)
                    return True
            toggle(adj,a,b)
    alpha.cache_clear()
    return False

start = monotonic()
stats = {d:Counter() for d in range(4,11)}
stop = False
for seed in range(32):
    for d in stats:
        if monotonic()-start > 215 or run(d,seed,stats[d]):
            stop = True
            break
    if stop:
        break
for d,c in stats.items():
    print(d,dict(sorted(c.items())))
```
