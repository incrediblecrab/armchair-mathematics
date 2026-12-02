```python
from itertools import permutations, product, combinations
from functools import reduce, lru_cache
from operator import xor
from hashlib import sha256
import numpy as np

H = [(4+i, i) for i in range(4)] + [(4+i, i+1) for i in range(3)]
N = 1 << 21
ALL = (1 << N) - 1
V = (1 << 16) - 1
deletions = [sum(1 << v for v in s) for n in range(3)
             for s in combinations(range(16), n)]
assert len(deletions) == 137

def bitcolumn(j):
    if j < 3:
        pattern = bytes([(0xaa, 0xcc, 0xf0)[j]])
    else:
        half = 1 << (j-3)
        pattern = bytes(half) + b'\xff' * half
    return int.from_bytes(pattern * ((N//8)//len(pattern)), 'little')

col = [bitcolumn(j) for j in range(21)]

def unpack(b):
    return np.unpackbits(np.frombuffer(b.to_bytes(N//8, 'little'), np.uint8),
                         bitorder='little').astype(bool)

def parity_filter(A):
    adj = [[] for _ in range(8)]
    for i, (u,v) in enumerate(A):
        adj[u].append((v, 1 << i))
    for u,v in H:
        adj[u].append((v, 0))
    killed = []
    for s,t in H:
        paths = []
        def dfs(u, interior, mask):
            for v,w in adj[u]:
                if v == t:
                    if interior:
                        paths.append((interior, mask ^ w))
                elif v != s and not (interior >> v & 1) and interior.bit_count() < 4:
                    dfs(v, interior | (1 << v), mask ^ w)
        dfs(s, 0, 0)
        triples = set()
        for i,(a,x) in enumerate(paths):
            for j in range(i+1, len(paths)):
                b,y = paths[j]
                if a & b:
                    continue
                for c,z in paths[j+1:]:
                    if not ((a | b) & c):
                        triples.add(tuple(sorted((x,y,z))))
        even = {m: reduce(xor, (col[j] for j in range(21) if m >> j & 1), ALL)
                for tr in triples for m in tr}
        bad = 0
        for x,y,z in triples:
            bad |= even[x] & even[y] & even[z]
        killed.append(bad)
    return killed

# Enumerate actual lift partitions L,S,R. Only zero crossings, or a sole
# sheet-0 heavy crossing, can witness a rejection or an orbit's criticality.
def heavy_compatible_cuts():
    masks = np.arange(1, V, dtype=np.uint16)
    for S in deletions:
        live = V ^ S
        L = masks[((masks & S) == 0) & (masks != live)]
        R = live ^ L
        cat = np.zeros(len(L), dtype=np.uint8)
        for j,(u,v) in enumerate(H):
            for sheet,flag in [(0,1 << j), (8,128)]:
                crosses = ((L >> (u+sheet)) & (R >> (v+sheet)) & 1).astype(bool)
                cat[crosses] |= flag
        keep = (cat < 128) & ((cat & (cat - np.uint8(1))) == 0)
        cat = cat[keep]
        cat[cat == 0] = 128
        yield L[keep], R[keep], cat

cuts = list(heavy_compatible_cuts())

@lru_cache(None)
def subsets(m):
    if m == 0:
        return np.array([0], dtype=np.uint32)
    b = m & -m
    a = subsets(m ^ b)
    return np.concatenate((a, a+b))

def exact_flags(A):
    # For each cut, compute precisely the cube of signings having no
    # light crossing. A forbidden straight lift forces 1; crossed forces 0.
    cubes = set()
    for L,R,cat in cuts:
        left = [((L >> v) & 1).astype(bool) for v in range(16)]
        right = [((R >> v) & 1).astype(bool) for v in range(16)]
        one = np.zeros(len(L), dtype=np.uint32)
        zero = np.zeros_like(one)
        for j,(u,v) in enumerate(A):
            straight = (left[u] & right[v]) | (left[u+8] & right[v+8])
            crossed = (left[u] & right[v+8]) | (left[u+8] & right[v])
            one |= straight.astype(np.uint32) << j
            zero |= crossed.astype(np.uint32) << j
        ok = (one & zero) == 0
        codes = ((cat[ok].astype(np.uint64) << 42)
                 | (zero[ok].astype(np.uint64) << 21) | one[ok])
        cubes.update(map(int, np.unique(codes)))
    flags = np.zeros(N, dtype=np.uint8)
    for code in cubes:
        one, zero, cat = code & (N-1), (code >> 21) & (N-1), code >> 42
        free = (N-1) ^ (one | zero)
        ids = ((subsets(free >> 10)[:,None] << 10) | subsets(free & 1023) | one)
        flags[ids] |= cat
    return flags, len(cubes)

def reach(rows, root, live):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        new = rows[b.bit_length()-1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def audit(A, signing):
    rows = [0]*16
    rev = [0]*16
    edges = [(u,v,(signing >> j) & 1) for j,(u,v) in enumerate(A)]
    for u,v,w in edges + [(u,v,0) for u,v in H]:
        for s in range(2):
            a,b = u+8*s, v+8*(s^w)
            rows[a] |= 1 << b
            rev[b] |= 1 << a
    assert [(rows[v].bit_count(), rev[v].bit_count()) for v in range(16)] == (
        [(3,4)]*4 + [(4,3)]*4)*2
    for S in deletions:
        live = V ^ S
        root = (live & -live).bit_length()-1
        assert reach(rows, root, live) == reach(rev, root, live) == live
    witnesses = []
    for j,(u,v) in enumerate(H):
        mod = rows.copy()
        mod[u] ^= 1 << v
        for S in deletions:
            if S.bit_count() != 2 or S & ((1 << u) | (1 << v)):
                continue
            L = reach(mod, u, V ^ S)
            if not (L >> v & 1):
                witnesses.append((j, S, L))
                break
    return rows, witnesses

P = [p for p in permutations((1,2,3)) if all(i != v for i,v in enumerate(p))]
Q = [q for q in permutations((0,1,2)) if all(i != v for i,v in enumerate(q))]
assert len(P)*len(Q) == 6
pop = np.array([i.bit_count() for i in range(128)], dtype=np.uint8)
digest = sha256()
for p,q in product(P,Q):
    omitted = {(i,p[i]) for i in range(3)} | {(4+i,4+q[i]) for i in range(3)}
    A = sorted(({(b+i,b+j) for b in (0,4) for i in range(4) for j in range(4)
                 if i != j} - omitted) | {(i,4+i) for i in range(3)})
    assert len(A) == 21
    killed = parity_filter(A)
    survives = unpack(ALL ^ reduce(int.__or__, killed))
    flags, nc = exact_flags(A)
    for j,b in enumerate(killed):
        assert not np.any(unpack(b) & ((flags & (1 << j)) != 0))
    strong = (flags & 128) == 0
    score = pop[flags & 127]
    h = np.bincount(score[strong], minlength=8)
    hs = np.bincount(score[strong & survives], minlength=8)
    print("p,q", p,q, "cut_cubes", nc, "parity_survivors", int(survives.sum()),
          "strong_hist_0_to_7", h.tolist(), "strong_survivor_hist", hs.tolist(),
          flush=True)
    for label, pool in [('family',strong), ('survivors',strong & survives)]:
        if np.any(pool):
            best = int(score[pool].max())
            i = int(np.flatnonzero(pool & (score == best))[0])
            rows,w = audit(A,i)
            assert sum(1 << j for j,S,L in w) == int(flags[i])
            print(label, "best", best, "signing", i, "rows", rows,
                  "witnesses_(orbit,S_mask,L_mask)", w, flush=True)
    digest.update(bytes(p)+bytes(q)+flags.tobytes()+np.packbits(survives,bitorder='little').tobytes())
print("audit_sha256",digest.hexdigest())
```
