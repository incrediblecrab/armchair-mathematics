```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import reduce
from operator import or_

# Every mask escaping immediate capture by each of the four anchor triples
# contains a core: anchors plus one private transversal per omitted block.
# Enumerate ALL such cores up to permutations within/across blocks.
A = tuple(7 << (3*j) for j in range(4))
T = [sum(1 << x for x in t) for n in range(4) for t in combinations(range(12),n)]
part = ((0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2))
S4 = list(permutations(range(4)))

def relabel(col):
    names = {}
    return tuple(names.setdefault(x,len(names)) for x in col)

def key(cols, p):
    D = [{i:x for i,x in zip((i for i in range(4) if i!=j),c)}
         for j,c in enumerate(cols)]
    return tuple(relabel(D[j][i] for i in p if i!=j) for j in p)

cores = Counter(min(key(c,p) for p in S4) for c in product(part,repeat=4))

def vertices(c):
    R = [0]*4
    for j,col in enumerate(c):
        for i,x in zip((i for i in range(4) if i!=j),col):
            R[i] |= 1 << (3*j+x)
    return list(A)+R

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def p6(adj):
    def dfs(v,allowed,left):
        opts = adj[v] & allowed
        if left == 1: return bool(opts)
        rem = allowed & ~adj[v]
        return any(dfs(w,rem,left-1) for w in bits(opts))
    return any(dfs(v,((1<<len(adj))-1)^(1<<v),5) for v in range(len(adj)))

def adjacency(X):
    return [sum(1<<j for j,y in enumerate(X) if i!=j and not x&y)
            for i,x in enumerate(X)]

def envelope(B):
    adj = adjacency(B)
    ans = []
    cache = {}
    for t in T:
        if t in B:
            ans.append(t)
            continue
        nb = sum(1<<j for j,b in enumerate(B) if not b&t)
        if nb not in cache:
            ext = [n|(((nb>>j)&1)<<len(B)) for j,n in enumerate(adj)]+[nb]
            cache[nb] = not p6(ext)
        if cache[nb]: ans.append(t)
    return ans

def capture(B,E,m):
    # Exact for the envelope with >=6 anonymous symbols and cops restricted
    # to B.  Orbit of a robber with fixed trace t: 3-|t| anonymous symbols.
    # A pass stays in the orbit; moving between distinct orbits requires and
    # suffices that the fixed traces are disjoint.
    H = [n|(1<<i) for i,n in enumerate(adjacency(E))]
    full = (1<<len(E))-1
    C = list(combinations_with_replacement(range(len(B)),m))
    ix = {c:i for i,c in enumerate(C)}
    moves = [list(bits(n | (1<<i))) for i,n in enumerate(adjacency(B))]
    dest = [tuple({ix[tuple(sorted(d))] for d in product(*(moves[i] for i in c))})
            for c in C]
    occ = [reduce(or_,(1<<E.index(B[i]) for i in c),0) for c in C]
    W = occ[:]
    for depth in range(1,10000):
        Q = []
        for o,w in zip(occ,W):
            lost = full ^ w
            Q.append(o | sum(1<<i for i,n in enumerate(H) if not(n & lost)))
        V = [reduce(or_,(Q[j] for j in ds),0) for ds in dest]
        if full in V: return depth
        if W == V: return None
        W = V
    raise AssertionError("iteration limit")

stats = Counter()
weights = Counter()
hard = []
sizes = []
for c,weight in sorted(cores.items()):
    B = vertices(c)
    if p6(adjacency(B)):
        label = "P6 in compulsory core"
    else:
        E = envelope(B)
        sizes.append(len(E))
        depth = capture(B,E,3)
        if depth is None:
            label = "undecided"
            hard.append((''.join(str(v) for col in c for v in col),len(E)))
        else:
            label = "3 core cops win in "+str(depth)
    stats[label] += 1
    weights[label] += weight
print("core orbit count",len(cores),"column-partition count",sum(cores.values()))
print("orbit histogram",dict(stats),"weighted",dict(weights))
print("one-extension envelope sizes",dict(sorted(Counter(sizes).items())))
print("undecided (canonical column code, #allowed traces)",hard)
```
