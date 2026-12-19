```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np

def test(mask, limit=115):
    n, pins = 63, (1, 2, 3)
    exp, x = [], 1
    for _ in range(63):
        exp.append(x)
        x <<= 1
        if x & 64:
            x ^= 0x43
    assert x == 1 and len(set(exp)) == 63
    mul = np.zeros((64,64), dtype=np.uint8)
    inv = [0]*64
    for a,v in enumerate(exp):
        inv[v] = exp[-a % 63]
        for b,w in enumerate(exp):
            mul[v,w] = exp[(a+b) % 63]
    seen, I, k = set(), [], 0
    for i in range(n):
        if i in seen:
            continue
        j = i
        while j not in seen:
            seen.add(j)
            if mask >> k & 1:
                I.append(j)
            j = 2*j % n
        k += 1
    I.sort()
    cols = sorted(set(I)-set(pins))
    pos = {i:j for j,i in enumerate(cols)}
    A = np.zeros((n,len(cols)), dtype=np.uint8)
    chords = [[] for _ in range(n)]
    for k,i in enumerate(I):
        for j in I[k+1:]:
            s, w = (i+j)%n, inv[exp[i]^exp[j]]
            chords[s].append((i,j,w))
            if i in pos: A[s,pos[i]] ^= w
            if j in pos: A[s,pos[j]] ^= w
    B = A.copy()
    piv = []
    for c in range(len(cols)):
        r = len(piv)
        nz = np.flatnonzero(B[r:,c])
        if not len(nz): continue
        t = r+int(nz[0])
        B[[r,t]] = B[[t,r]]
        B[r] = mul[inv[B[r,c]], B[r]]
        fac = B[:,c].copy()
        fac[r] = 0
        B ^= mul[fac[:,None], B[r]]
        piv.append(c)
    free = sorted(set(range(len(cols)))-set(piv))
    d = len(free)
    K = np.zeros((len(cols),d), dtype=np.uint8)
    K[free] = np.eye(d,dtype=np.uint8)
    K[piv] = B[:len(piv),free]
    assert not np.bitwise_xor.reduce(mul[A[:,:,None],K[None,:,:]],axis=1).any()
    H = np.zeros((n,d),dtype=np.uint8)
    H[cols] = K
    pack = lambda v: int.from_bytes(bytes(v), "little")
    def odd(values):
        keep = set()
        for v in values:
            if v in keep: keep.remove(v)
            else: keep.add(v)
        return tuple(sorted(keep))
    forms = tuple(odd(pack(mul[w,H[i]^H[j]]) for i,j,w in ch) for ch in chords)
    print(f"{mask:#x} rank={len(piv)} free={[cols[c] for c in free]} "
          f"residual sizes={dict(sorted(Counter(map(len,forms)).items()))}", flush=True)

    tables = [bytes(row) + bytes(192) for row in mul]
    def scale(a, v):
        return int.from_bytes(v.to_bytes(d,'little').translate(tables[a]),'little')
    def shift(v):
        return 8*((v.bit_length()-1)//8)
    @lru_cache(maxsize=16384)
    def normal(v):
        return scale(inv[v >> shift(v)],v)
    @lru_cache(maxsize=8192)
    def multiples(v):
        return tuple(scale(a,v) for a in range(64))

    nodes, repeats, leaves = Counter(), Counter(), Counter()
    survivors = []
    visited = set()
    started = monotonic()
    def visit(eq, groups):
        if monotonic()-started > limit:
            raise TimeoutError
        dim = d-len(eq)
        if eq in visited:
            repeats[dim] += 1
            return
        visited.add(eq)
        nodes[dim] += 1
        active = sorted(((len(g),s,g) for s,g in enumerate(groups) if g))
        if not active:
            leaves[dim] += 1
            if dim and len(survivors)<12:
                survivors.append(tuple(hex(v) for v in eq))
            return
        if dim == 1:
            leaves[0] += 1
            return
        opts, choice = None, None
        for size,s,g in active[:4]:
            for f in g[:3]:
                hyp = {normal(f^h) for h in g if h!=f}
                if opts is None or len(hyp)<len(opts):
                    opts, choice = hyp, (s, g.index(f), size)
                if len(opts)==1: break
            if len(opts)==1: break
        if not eq:
            print("root branch: (class, form index, odd form count), #hyperplanes =",
                  choice, len(opts), flush=True)
        for u in sorted(opts):
            sh, tab = shift(u), multiples(u)
            def restrict(f):
                return f ^ tab[(f >> sh) & 63]
            child = tuple(sorted([restrict(v) for v in eq]+[u]))
            if child in visited:
                repeats[dim-1] += 1
                continue
            visit(child, tuple(odd(restrict(f) for f in g) for g in groups))
    try:
        visit((),forms)
        status = "exhaustive"
    except TimeoutError:
        status = "time cap; partial only"
    print(f"{mask:#x} {status} nodes_by_dimension={dict(sorted(nodes.items()))} "
          f"cache_hits={dict(sorted(repeats.items()))} "
          f"terminal_counts={dict(sorted(leaves.items()))} "
          f"sample_surviving_subspaces_as_packed_equations={survivors}",flush=True)

for m in (0x1dfe,0x17de):
    test(m)
```
