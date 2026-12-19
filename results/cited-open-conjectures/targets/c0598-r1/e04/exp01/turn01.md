```python
import tempfile, time
from pathlib import Path

src = r'''
import itertools as it
import numpy as np
from functools import lru_cache

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def path(G, k):
    full = (1 << len(G)) - 1
    def dfs(p, free):
        if len(p) == k:
            return p
        a = G[p[-1]]
        for w in bits(a & free):
            hit = dfs(p + (w,), free & ~a)
            if hit is not None:
                return hit
    for v in range(len(G)):
        hit = dfs((v,), full ^ (1 << v))
        if hit is not None:
            return hit

def columns(masks, n):
    a = np.asarray(masks, dtype=np.uint32)
    return [int.from_bytes(np.packbits((a & (1 << j)) != 0,
                                       bitorder='little').tobytes(), 'little')
            for j in range(n)]

def extend(G, masks, M, k):
    # masks is the exact list of admissible one-vertex neighborhoods into G.
    h = len(G)
    hi = 1 << h
    B = tuple(a | (hi if M & (1 << i) else 0) for i,a in enumerate(G)) + (M,)
    raw = masks + [m | hi for m in masks]
    live = (1 << len(raw)) - 1
    col = columns(raw, h + 1)
    # A newly forbidden path must contain both new vertices. Deleting the
    # prospective vertex leaves one path or two anticomplete paths on S.
    for cc in it.combinations(range(h), k - 2):
        vs = cc + (h,)
        S = hi | sum(1 << v for v in cc)
        ends = degsum = 0
        for v in vs:
            d = (B[v] & S).bit_count()
            if d > 2:
                break
            degsum += d
            if d < 2:
                ends |= 1 << v
        else:
            if degsum not in (2*(k-2), 2*(k-3)):
                continue
            rem, bad, groups = S, live, 0
            while rem and bad:
                front = rem & -rem
                comp = front
                while front:
                    step = 0
                    for v in bits(front):
                        step |= B[v]
                    front = step & rem & ~comp
                    comp |= front
                rem ^= comp
                E = comp & ends
                if not E:
                    bad = 0
                    break
                x = 0
                for v in bits(E):
                    x ^= col[v]
                bad &= x
                groups += 1
            if bad and groups in (1, 2):
                for v in bits(S & ~ends):
                    bad &= ~col[v]
                live &= ~bad
    packed = np.frombuffer(live.to_bytes((len(raw)+7)//8, 'little'), dtype=np.uint8)
    valid = np.flatnonzero(np.unpackbits(packed, bitorder='little'))
    return B, [raw[i] for i in valid]

def seed(k, mask):
    q = k - 3
    n = 2*q + 2
    z, r = q, q + 1
    edges = [(i,i+1) for i in range(q+1)]
    for i in range(q):
        edges.extend([(i,r+1+i), (r,r+1+i)])
    for j,(u,v) in enumerate(it.combinations(range(r+1,n),2)):
        if mask & (1 << j):
            edges.append((u,v))
    graph = [0]*n
    for a,b in edges:
        graph[a] |= 1 << b
        graph[b] |= 1 << a
    G, masks = (), [0]
    for v in range(n):
        m = graph[v] & ((1 << v)-1)
        if m not in masks:
            assert path(graph,k) is not None
            return None
        G, masks = extend(G, masks, m, k)
    assert tuple(graph) == G and path(G,k) is None
    K = tuple(range(q))
    req = [(K,r)] + [(tuple(v for v in K if v != i) + (z,),r+1+i)
                      for i in K]
    return G, masks, req

@lru_cache(None)
def layout(n,q):
    Q = list(it.combinations_with_replacement(range(n),q))
    ids = {c:j for j,c in enumerate(Q)}
    coords = np.array(Q, dtype=np.intp)
    ix = tuple(coords.T)
    lookup = np.zeros((n,)*q, dtype=np.int32)
    lookup[ix] = np.arange(len(Q),dtype=np.int32)
    axes = np.indices((n,)*q, dtype=np.int16)
    axes.sort(axis=0)
    lookup = lookup[tuple(axes)]
    repeats = np.array([len(set(c)) < q for c in Q])
    return Q, ids, ix, coords, lookup, repeats

def node(G, masks, req, k, regression=False, distinct=False):
    n, q = len(G), k - 3
    assert n < 32
    full = (1 << n) - 1
    Q, ids, ix, coords, lookup, repeats = layout(n,q)
    N = [a | (1 << i) for i,a in enumerate(G)]
    nbr = [list(bits(a)) for a in N]
    S0 = full ^ np.bitwise_or.reduce(np.array(N,dtype=np.uint32)[coords],axis=1)
    col = columns(masks,n)
    allm = (1 << len(masks)) - 1
    non = [allm ^ x for x in col]
    avail = []
    fresh = []
    for c in Q:
        a = allm
        for v in c:
            a &= non[v]
        avail.append(a)
        fresh.append(sum(1 << r for r in range(n) if a & col[r]))
    fresh = np.array(fresh,dtype=np.uint32)
    luts = []
    for offset in range(0,n,8):
        tab = [0] * (1 << min(n-offset,8))
        for b in range(1,len(tab)):
            low = b & -b
            tab[b] = tab[b ^ low] | N[offset + low.bit_length()-1]
        luts.append(np.array(tab,dtype=np.uint32))

    def solve(permit_fresh, once):
        S = S0.copy()
        rounds = 0
        while True:
            T = fresh.copy() if permit_fresh else np.zeros_like(S)
            for j,tab in enumerate(luts):
                T |= tab[(S >> (8*j)) & (len(tab)-1)]
            if distinct:
                T[repeats] = full
            # AND over the Cartesian product of the cops' closed neighborhoods.
            grid = T[lookup]
            for j in range(q):
                out = np.empty_like(grid)
                old, new = grid.swapaxes(0,j), out.swapaxes(0,j)
                for v,L in enumerate(nbr):
                    new[v] = np.bitwise_and.reduce(old[L],axis=0)
                grid = out
            nxt = S & grid[ix]
            if np.array_equal(nxt,S):
                return S, rounds
            rounds += 1
            if once:
                return nxt, rounds
            S = nxt

    S, rounds = solve(True, regression)
    if any(not (int(S[ids[c]]) & (1 << r)) for c,r in req):
        return 'L', rounds, None
    best = None
    bestm = 0
    for c,r in req:
        dests = {tuple(sorted(d)) for d in it.product(*(nbr[v] for v in c))}
        for d in dests:
            j = ids[d]
            if (distinct and repeats[j]) or (N[r] & int(S[j])):
                continue
            F = avail[j] & col[r]
            key = (F.bit_count(),r,d,c)
            if best is None or key < best:
                best, bestm = key,F
    if best is not None:
        assert bestm
        return 'B', rounds, (best[2], [masks[j] for j in bits(bestm)])
    if not regression:
        exact, erounds = solve(False,False)
        if np.all(exact != 0):
            assert not distinct and path(G,k) is None
            return 'W', erounds, (G, sum(int(s).bit_count() for s in exact),
                                   len(exact), all(int(exact[ids[c]]) & (1<<r)
                                                   for c,r in req))
    return 'U', rounds, None

def replay(mask,distinct=False):
    start = seed(6,mask)
    if start is None:
        return 'P'
    counts = [0,0,0,0]
    def visit(G,masks,req):
        typ,_,move = node(G,masks,req,6,True,distinct)
        counts[2] = max(counts[2],len(G))
        if typ == 'L':
            counts[1] += 1
        elif typ == 'B':
            counts[0] += 1
            D,F = move
            for m in F:
                B,valid = extend(G,masks,m,6)
                visit(B,valid,req + [(D,len(G))])
        else:
            counts[3] += 1
    visit(*start)
    return tuple(counts)
'''
with tempfile.NamedTemporaryFile(mode='w', suffix='_pk_seed.py', delete=False) as f:
    f.write(src)
    print("Reusable search code:", f.name, flush=True)
exec(src)
t0 = time.monotonic()
targets = [(0,1,8,0),(3,1,11,0),(23,18,16,0),(16,11,14,0),
           (4,1,12,0),'P',(40,27,14,0),(159,163,19,0)]
for m,target in enumerate(targets):
    got = replay(m)
    print("k6",m,got,"match",got==target,flush=True)
    if got != target:
        alt = replay(m,True)
        print("k6 distinct-destination regression",m,alt,"match",alt==target,flush=True)

from collections import defaultdict
groups = defaultdict(list)
branches = []
for m in range(64):
    root = seed(7,m)
    if root is None:
        groups['induced P7'].append(m)
        continue
    G,valid,req = root
    # Direct DFS independently checks every admissibility bit at every valid root.
    A = set(valid)
    for M in range(1 << len(G)):
        H = tuple(x | ((1 << len(G)) if M & (1<<i) else 0)
                  for i,x in enumerate(G)) + (M,)
        assert (M in A) == (path(H,7) is None)
    typ, rounds, move = node(*root,7)
    groups[typ].append(m)
    if typ == 'B':
        branches.append((m,len(move[1]),rounds))
    elif typ == 'W':
        print("verified witness",m,move,flush=True)
print("k7 root classifications",dict(groups),flush=True)
print("k7 branches (mask, number of children, strict deletion rounds)",branches,flush=True)
print("seconds",round(time.monotonic()-t0,2),flush=True)
```
