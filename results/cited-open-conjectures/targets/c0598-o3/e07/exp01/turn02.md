```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
import networkx as nx

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def haspath(A, k):
    def go(v, avail, left):
        return left == 1 or any(go(w, avail & ~A[v], left-1)
                                for w in bits(avail & A[v]))
    return any(go(v, ((1 << len(A))-1) ^ (1 << v), k) for v in range(len(A)))

def scaffold(core, priv, m):
    A = core[:] + [0]*len(priv)
    for i,d in enumerate(priv,5):
        A[d] |= 1 << i
        A[i] = 1 << d
    for j,(u,v) in enumerate(combinations(range(5,len(A)),2)):
        if m >> j & 1:
            A[u] |= 1 << v
            A[v] |= 1 << u
    return A

# All labelled restrictions of a P6 to its first h labels. For h=4
# the last two labels must be adjacent, because only robber edges are needed.
def templates(h):
    out = defaultdict(set)
    pairs = list(combinations(range(h),2))
    for p in permutations(range(6)):
        if h == 4 and abs(p[4]-p[5]) != 1:
            continue
        key = sum(1 << j for j,(u,v) in enumerate(pairs) if abs(p[u]-p[v])==1)
        vals = tuple(sum(1 << u for u in range(h) if abs(p[u]-p[t])==1)
                     for t in range(h,6))
        out[key].add(vals)
    return out

TM = {h:templates(h) for h in (4,5)}
@lru_cache(None)
def projections(n, sub):
    groups = [0]*(1 << len(sub))
    mask = sum(1 << v for v in sub)
    free = ((1 << n)-1) ^ mask
    multi = 0
    z = free
    while True:
        multi |= 1 << z
        if not z:
            break
        z = (z-1) & free
    for a in range(len(groups)):
        groups[a] = multi << sum(1 << sub[i] for i in bits(a))
    return groups

def patterns(A,h):
    pairs = list(combinations(range(h),2))
    for sub in combinations(range(len(A)),h):
        key = sum(1 << j for j,(i,k) in enumerate(pairs) if A[sub[i]] >> sub[k] & 1)
        if key in TM[h]:
            yield projections(len(A),sub), TM[h][key]

def overgraph(A):
    n = len(A)
    valid = sum(1 << t for t in range(1 << n) if t & 31)
    for groups, vals in patterns(A,5):
        for (u,) in vals:
            valid &= ~groups[u]
    traces = list(bits(valid))
    # Compact indices on B plus its actually admissible one-vertex extensions.
    index = {x:n+i for i,x in enumerate(traces)}
    alltypes = ((1 << len(traces))-1) << n
    R = A[:] + [0]*len(traces)
    for t,i in index.items():
        R[i] = t | alltypes
        for v in bits(t):
            R[v] |= 1 << i
    for groups, vals in patterns(A,4):
        compact = {}
        for u,v in vals:
            if v not in compact:
                compact[v] = sum(1 << index[t] for t in bits(groups[v] & valid))
            forbid = compact[v]
            if forbid:
                for t in bits(groups[u] & valid):
                    R[index[t]] &= ~forbid
    for i in range(len(R)):
        R[i] &= ~(1 << i)
    return R, traces

def game(B,R):
    n = len(B)
    places = list(combinations(range(n),3))
    idx = {c:i for i,c in enumerate(places)}
    nb = [tuple(bits(B[v] | (1 << v))) for v in range(n)]
    moves = [sorted({idx[t] for p in product(*(nb[v] for v in c))
                     if (t := tuple(sorted(p))) in idx}) for c in places]
    closed = [q | (1 << v) for v,q in enumerate(R)]
    full = (1 << len(R))-1
    safe = [full & ~(closed[a]|closed[b]|closed[c]) for a,b,c in places]
    rd = 0
    while all(safe):
        pre = {}
        for s in set(safe):
            p = 0
            for r in bits(s):
                p |= closed[r]
                if p == full:
                    break
            pre[s] = p
        at = [pre[s] for s in safe]
        new = []
        for s,js in zip(safe,moves):
            for j in js:
                s &= at[j]
                if not s:
                    break
            new.append(s)
        rd += 1
        if new == safe:
            return True, rd, sum(s.bit_count() for s in safe)
        safe = new
    return False, rd, 0

def guaranteed4(B,R):
    closed = [R[v] | (1 << v) for v in range(len(B))]
    full = (1 << len(R))-1
    for c in combinations(range(len(B)),4):
        a,b,d,e = c
        if closed[a]|closed[b]|closed[d]|closed[e] != full:
            continue
        s = 1 << a
        target = sum(1 << i for i in c)
        for _ in range(3):
            for v in tuple(bits(s)):
                s |= B[v] & target
        if s == target:
            return True
    return False

total = Counter()
for ix,G in sorted(((ix,G) for ix,G in enumerate(nx.graph_atlas_g())
                    if len(G)==5 and nx.is_connected(G)),
                   key=lambda ig:(haspath([sum(1<<j for j in ig[1][i]) for i in range(5)],4),ig[0])):
    core = [sum(1<<j for j in G[i]) for i in range(5)]
    priv = sorted(set(range(5))-set(nx.articulation_points(G)))
    pairs = list(combinations(priv,2))
    pi = {p:i for i,p in enumerate(pairs)}
    maps = {tuple(pi[tuple(sorted((a[u],a[v])))] for u,v in pairs)
            for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
    todo = set(range(1 << len(pairs)))
    ct = Counter()
    survivors = []
    sizes = []
    while todo:
        m = min(todo)
        todo.difference_update(sum(1<<a[j] for j in bits(m)) for a in maps)
        B = scaffold(core,priv,m)
        if haspath(B,6):
            continue
        ct['scaffolds'] += 1
        R,tr = overgraph(B)
        sizes.append(len(tr))
        # Independently validate a deterministic sample of single traces and pairs.
        for t in range(1,1<<len(B),37):
            if t & 31:
                T = [q | (((t>>i)&1)<<len(B)) for i,q in enumerate(B)] + [t]
                assert (t in tr) == (not haspath(T,6))
        for i in range(0,len(tr),17):
            for j in range(i+1,len(tr),31):
                n = len(B)
                t,u = tr[i],tr[j]
                T = [q | ((t>>v&1)<<n) | ((u>>v&1)<<(n+1)) for v,q in enumerate(B)]
                T += [t | (1<<(n+1)),u | (1<<n)]
                assert bool(R[n+i]>>(n+j)&1) == (not haspath(T,6))
        g4 = guaranteed4(B,R)
        ev,rd,states = game(B,R)
        ct['guaranteed4'] += g4
        ct['abstract_win'] += not ev
        ct['excluded_union'] += (g4 or not ev)
        if ev and not g4:
            survivors.append((m,len(tr),states))
    total.update(ct)
    print(ix, dict(ct), 'trace range', (min(sizes),max(sizes)) if sizes else None,
          'unresolved (private mask,types,states)',survivors, flush=True)
print('totals',dict(total))
```
