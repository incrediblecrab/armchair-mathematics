```python
from pathlib import Path
from tempfile import mkdtemp
from collections import Counter
import networkx as nx

print("Possible local catalogs:", [
    str(p) for p in Path(".").glob("*")
    if p.suffix.lower() in {".g6", ".s6", ".txt", ".json", ".pkl", ".gz", ".npz"}
    or any(s in p.name.lower() for s in ("catalog", "residual", "graph6"))
][:80])

work = Path(mkdtemp(prefix="p6_deg9_", dir="."))
source = r'''
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def has_p6(A):
    def extend(v, available, size):
        choices = A[v] & available
        if size == 5:
            return bool(choices)
        rest = available & ~A[v]
        return any(extend(w, rest, size+1) for w in bits(choices))
    full = (1 << len(A))-1
    return any(extend(i, full ^ (1 << i), 1) for i in range(len(A)))

def comps(A):
    rem = (1 << len(A))-1
    while rem:
        reached = frontier = rem & -rem
        while frontier:
            nxt = 0
            for i in bits(frontier):
                nxt |= A[i]
            frontier = nxt & ~reached
            reached |= frontier
        yield reached
        rem &= ~reached

def add(A, mask):
    b = 1 << len(A)
    return tuple(x | (b if mask >> i & 1 else 0) for i,x in enumerate(A)) + (mask,)

def one_mobile_wins(A, B):
    # The robber is confined to B by a separate stationary guard.
    # W[i] is the bitset of robber starts won with the mobile cop at i.
    closed = [v | (1 << i) for i,v in enumerate(A)]
    moves = [list(bits(z)) for z in closed]
    reply = {r: closed[r] & B for r in bits(B)}
    W = [v & B for v in closed]
    while B not in W:
        after = [sum(1 << r for r,nb in reply.items() if not (nb & ~w)) for w in W]
        U = W[:]
        for i,js in enumerate(moves):
            for j in js:
                U[i] |= after[j]
        if U == W:
            return False
        W = U
    return True
'''
(work / "core.py").write_text(source)
exec(source)

import json
atlas = nx.graph_atlas_g()
seeds = []
for d in (6, 7, 8):
    n = 12-d   # vertices of S = R - N_R[h]
    stats = Counter()
    for H in atlas:
        if len(H) != n:
            continue
        S = tuple(sum(1 << w for w in H[v]) for v in range(n))
        if has_p6(S):
            continue
        hard = [B for B in comps(S) if not one_mobile_wins(S,B)]
        if not hard:
            continue
        assert len(hard) == 1
        B = hard[0]
        stats["hard_S"] += 1
        Sh = add(S,0)
        types = []
        for mask in range(1 << n):
            if mask.bit_count()+1 > d:
                continue
            A = add(Sh, mask | (1 << n))
            if max(a.bit_count() for a in A) > d or has_p6(A):
                continue
            if not one_mobile_wins(A,B):
                types.append(mask)
        if not any(t & B for t in types):
            continue  # R is connected, so an entrance must reach B.
        stats["attachable_S"] += 1
        stats["types_touching_hard_component"] += sum(bool(t & B) for t in types)
        seeds.append(dict(d=d, S=S, B=B, types=types))
    print("internal maximum degree", d, dict(stats))
(work / "inner_seeds.json").write_text(json.dumps(seeds))
print("Work directory:", work, "seeds saved:", len(seeds))
```
