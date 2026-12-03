```python
from itertools import product
from collections import Counter
import hashlib
import time
import numpy as np

start = time.monotonic()

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def add(A, m):
    b = 1 << len(A)
    return tuple(a | (b if m >> i & 1 else 0) for i, a in enumerate(A)) + (m,)

def paths(A, limit):
    V = (1 << len(A)) - 1
    def walk(s, v, S, available, length):
        if s <= v:
            yield length, S, s, v, available & ~A[v]
        if length < limit:
            for w in vertices(available & A[v]):
                b = 1 << w
                yield from walk(s, w, S | b, available & ~A[v] & ~b, length+1)
    for s in range(len(A)):
        yield from walk(s, s, 1 << s, V ^ (1 << s), 1)

def columns(T, n):
    return [int.from_bytes(np.packbits((T & (1 << i)) != 0,
                                       bitorder="little").tobytes(), "little")
            for i in range(n)]

def valid_types(A, parent=None):
    n = len(A)
    if parent is None:
        T = np.arange(1 << n, dtype=np.uint64)
        anchor = 0
    else:
        anchor = 1 << (n-1)
        T = np.concatenate((parent, parent | anchor))
    col = columns(T, n)
    full = (1 << len(T)) - 1
    bad = 0
    parts = [[] for _ in range(8)]
    # Deleting the fresh vertex from a P8 leaves a P7 or two
    # anticomplete paths totaling seven vertices. In each component
    # its neighbourhood must be precisely one endpoint.
    for l, S, u, v, far in paths(A, 7):
        if l == 7 and anchor and not (S & anchor):
            continue
        hits = col[u] if u == v else col[u] ^ col[v]
        for j in vertices(S & ~((1 << u) | (1 << v))):
            hits &= ~col[j]
        if l == 7:
            bad |= hits
        elif hits:
            parts[l].append((S, far, hits))
    for l in (1, 2, 3):
        others = parts[7-l]
        old_filter = [p for p in others if p[0] & anchor] if anchor else others
        for S, far, h in parts[l]:
            bs = others if not anchor or S & anchor else old_filter
            together = 0
            for Z, _, g in bs:
                if Z & far == Z:
                    together |= g
            bad |= h & together
    raw = (full & ~bad).to_bytes((len(T)+7)//8, "little")
    keep = np.unpackbits(np.frombuffer(raw, dtype=np.uint8),
                         bitorder="little", count=len(T)).astype(bool)
    return T[keep]

A = [0]*12
edges = ([(i,i+1) for i in range(6)] +
         [(i,7+i) for i in range(5)] + [(6,7+i) for i in range(5)] +
         [(7,8),(7,10)])
for i,j in edges:
    A[i] |= 1 << j
    A[j] |= 1 << i
A = tuple(A)
K = tuple(range(5))
obs = [(K,6)] + [(tuple(sorted((set(K)-{i}) | {5})),7+i) for i in K]
assert not any(l == 8 for l,*_ in paths(A,8))
T = valid_types(A)
D0 = (0,1,2,4,5)
def guarded(A,D):
    g = 0
    for d in D:
        g |= A[d] | (1 << d)
    return g
assert ((1 << 11) | A[11]) & ~guarded(A,D0) == 0
dm = sum(1 << d for d in D0)
forced = [int(x) for x in T if int(x) & (1<<11) and not int(x) & dm]
assert forced == [2120], forced
A = add(A, forced[0])
obs.append((D0,12))
print("seed types",len(T),"first fresh",forced,flush=True)

nodes = Counter()
limits = Counter()
log = []
digest = hashlib.sha256()
first_open = []
def search(A, parent, obs, history):
    n = len(A)
    if time.monotonic()-start > 225:
        limits["time"] += 1
        return False
    if n > 28 or len(parent) > 90000:
        limits["resource"] += 1
        if not first_open:
            first_open.append(history)
        return False
    T = valid_types(A, parent)
    col = columns(T, n)
    full = (1 << len(T))-1
    closed = [a | (1 << i) for i,a in enumerate(A)]
    steps = [tuple(vertices(a)) for a in closed]
    best = None
    for C,r in sorted(obs, key=lambda x:(x[1],x[0])):
        assert not guarded(A,C) & (1 << r)
        moves = set(tuple(sorted(ds)) for ds in product(*(steps[c] for c in C)))
        for D in sorted(moves):
            if closed[r] & ~guarded(A,D):
                continue
            h = col[r]
            for d in D:
                h &= ~col[d]
            key = (h.bit_count(),r,D,C)
            if best is None or key < best[0]:
                best = (key,h)
                if not h:
                    break
        if best and best[0][0] == 0:
            break
    if best is None:
        limits["no forced move"] += 1
        if not first_open:
            first_open.append(history)
        return False
    (cnt,r,D,C), h = best
    choices = tuple(int(T[i]) for i in vertices(h))
    nodes[n,cnt] += 1
    record = (history,r,D,choices)
    digest.update((repr(record)+"\n").encode())
    if len(log)<60:
        log.append(record)
    if sum(nodes.values()) <= 12:
        print("node",n,"types",len(T),"move",r,D,"branches",cnt,choices[:12],flush=True)
    for m in choices:
        if not search(add(A,m), T, obs+[(D,n)], history+(m,)):
            return False
    return True

complete = search(A,T,obs,())
print("complete",complete,"nodes by (order,child count)",sorted(nodes.items()))
print("cutoffs",dict(limits),"first open",first_open,"trace SHA256",digest.hexdigest())
print("preorder records (prior masks, robber, cop destination, all fresh masks):")
for row in log:
    print(row)
```
