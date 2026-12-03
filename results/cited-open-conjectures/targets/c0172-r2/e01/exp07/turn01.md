```python
from itertools import product
from functools import lru_cache
from collections import deque
from time import monotonic
import numpy as np

# Ports of (A,B,C) are AB and AC. At a subdivision with center X:
# S takes the short dual route ABX -> ACX, crossing AX.
# L takes the long route ABX -> BCX -> ACX, crossing BX and CX.
# Recurse between the entry and exit sides of each visited child.
# An unvisited child gets an intact stack of the same remaining depth.
# At depth zero the route visits the single face and crosses no internal edge.
# The intact root edges are never crossed/deleted. Take the merged face as outer.

triples = list(product(range(4), repeat=3))
def canon(t):
    used = list(dict.fromkeys(t))
    return tuple(used.index(x) for x in t)
patterns = sorted(set(map(canon, triples)))
idx = {c:i for i,c in enumerate(patterns)}
sat4 = [15 if i.bit_count() >= 3 else i for i in range(16)]
sat = [sum(sat4[(i >> (4*j)) & 15] << (4*j) for j in range(4))
       for i in range(65536)]
pc = int.bit_count

# Maximal signatures suffice: all uses of a mask are monotone, and a
# signature is discarded only if ONE attainable signature dominates it.
def maximal(xs):
    a = set(xs)
    if len(a) < 2:
        return tuple(sorted(a))
    top = 0
    for v in a:
        top |= v
    if top in a:
        return (top,)
    if len(a) > 400:
        n = max(1, top.bit_length())
        ar = np.zeros(1 << n, dtype=np.int32)
        ids = np.fromiter(a, dtype=np.int32)
        ar[ids] = 1
        for j in range(n):
            t = ar.reshape(-1, 2, 1 << j)
            t[:,0,:] += t[:,1,:]
        return tuple(sorted(map(int, ids[ar[ids] == 1])))
    best = []
    for v in sorted(a, key=pc, reverse=True):
        if not any((v & w) == v for w in best):
            best.append(v)
    return tuple(sorted(best))

def join(a, b):
    return maximal(sat[x | y] for x in a for y in b)

# Table = capped corner counts and five rows up to color renaming.
# In each row a signature has one 4-bit neighbor mask per corner.
# Mask 15 means "already has at least three colors".
empty = ((0,0,0), tuple((0,) for _ in patterns))

@lru_cache(None)
def expand(T, colors, places):
    used = list(dict.fromkeys(colors))
    perm = used + [i for i in range(4) if i not in used]
    masks = [sum(1 << perm[k] for k in range(4) if (m >> k) & 1)
             for m in range(16)]
    row = T[1][idx[canon(colors)]]
    return tuple(sum(masks[(v >> (4*j)) & 15] << (4*i)
                     for j,i in enumerate(places)) for v in row)

def layout(mode, U, T):
    if mode == 'I':
        return [(U,(0,1,3)),(U,(1,2,3)),(U,(0,2,3))], (0,1,2)
    if mode == 'S':
        return [(T,(0,1,3)),(U,(1,2,3)),(T,(0,2,3))], (1,2)
    return [(T,(1,0,3)),(T,(3,1,2)),(T,(2,0,3))], (0,)

@lru_cache(None)
def step(mode, U, T):
    children, keep = layout(mode, U, T)
    deg = [0]*4
    for u in keep:
        deg[u] += 1
        deg[3] += 1
    for K, places in children:
        for j,i in enumerate(places):
            deg[i] += K[0][j]
    deg = tuple(min(3,d) for d in deg)
    rows = []
    for t in patterns:
        out = set()
        for x in range(4):
            c = t + (x,)
            v = 0
            for u in keep:
                v |= (1 << x) << (4*u)
                v |= (1 << c[u]) << 12
            parts = [expand(K, tuple(c[i] for i in ps), ps) for K,ps in children]
            if not all(parts):
                continue
            states = (sat[v],)
            for part in sorted(parts, key=len):
                states = join(states, part)
            out.update(z & 4095 for z in states if pc(z >> 12) >= deg[3])
        rows.append(maximal(out))
    return deg[:3], tuple(rows)

def accepted(T):
    counts, rows = T
    def ok(t, z):
        for i in range(3):
            m = (z >> (4*i)) & 15
            for j in range(3):
                if j != i:
                    m |= 1 << t[j]
            if pc(m) < min(3, counts[i] + 2):
                return False
        return True
    return tuple(sum(ok(t,z) for z in row) for t,row in zip(patterns,rows))

# Independent shallow check, enumerating actual vertex colorings, including
# nonproper ones, and comparing entire reduced tables, not just SAT status.
def direct(word):
    adj = [set() for _ in range(3)]
    def edge(u,v):
        adj[u].add(v)
        adj[v].add(u)
    def fill(a,b,c,w):
        if not w:
            return
        x = len(adj)
        adj.append(set())
        m, tail = w[0], w[1:]
        intact = 'I'*len(tail)
        if m == 'I':
            for u in (a,b,c): edge(u,x)
            fill(a,b,x,intact); fill(b,c,x,intact); fill(a,c,x,intact)
        elif m == 'S':
            edge(b,x); edge(c,x)
            fill(a,b,x,tail); fill(b,c,x,intact); fill(a,c,x,tail)
        else:
            edge(a,x)
            fill(b,a,x,tail); fill(x,b,c,tail); fill(c,a,x,tail)
    fill(0,1,2,word)
    rows = []
    for t in patterns:
        out = set()
        for rest in product(range(4), repeat=len(adj)-3):
            c = t + rest
            seen = [{c[j] for j in ns} for ns in adj]
            if all(len(seen[i]) >= min(3,len(adj[i])) for i in range(3,len(adj))):
                out.add(sat[sum(sum(1 << k for k in seen[i]) << (4*i)
                                for i in range(3))])
        rows.append(maximal(out))
    return tuple(min(3,len(ns)) for ns in adj[:3]), tuple(rows)

for w in ('','I','S','L','II','SS','SL','LS','LL'):
    U = T = empty
    for m in reversed(w):
        U, T = step('I',U,U), step(m,U,T)
    assert direct(w) == T, w
print('Shallow direct checks passed. Canonical corner patterns:', patterns, flush=True)

# Explore exact table pairs under prepending S or L. Closure, if reached,
# covers every word, including all positive p,q,r, without sampling depths.
start = monotonic()
pairs = [(empty,empty)]
number = {pairs[0]:0}
words = ['']
todo = deque([0])
edges = {}
while todo and len(pairs) <= 150 and monotonic()-start < 215:
    i = todo.popleft()
    U,T = pairs[i]
    V = step('I',U,U)
    dest = []
    for m in 'SL':
        new = (V, step(m,U,T))
        if new not in number:
            number[new] = len(pairs)
            pairs.append(new)
            words.append(m+words[i])
            todo.append(number[new])
        dest.append(number[new])
    edges[i] = tuple(dest)
    if i < 40:
        print(i, repr(words[i]), 'counts', T[0], 'accepted', accepted(T),
              'prepend S,L ->', edges[i], flush=True)
print('states',len(pairs),'expanded',len(edges),'closed',not todo,
      'failed representatives',[words[i] for i,(_,T) in enumerate(pairs)
                                if not any(accepted(T))],
      'seconds', round(monotonic()-start,2), flush=True)
```
