```python
from itertools import product
from functools import lru_cache

# Build unrestricted sector records (left/right rung colors, four seam
# neighborhood masks, hub neighborhood mask). Fixing the hub to 0 loses
# only a global palette permutation. In particular a=b and A=B are allowed.
def mask(colors):
    z = 0
    for c in colors:
        z |= 1 << c
    return z

def satmask(z):
    return 15 if z.bit_count() >= 3 else z

def records(tile):
    shape, flags = divmod(tile, 4)
    h,a,b,A,B,q = range(6)
    quad = (a,b,B,A)
    strip = ([(a,b,B),(a,B,A)] if shape == 0 else
             [(a,b,A),(b,B,A)] if shape == 1 else
             [(quad[k],quad[(k+1)%4],q) for k in range(4)])
    faces = [(h,a,A)] + strip
    marked = ([faces[0]] if flags & 2 else []) + (strip if flags & 1 else [])
    nb = 5 + int(shape == 2)
    adj = [set() for _ in range(nb)]
    for f in faces:
        for i in range(3):
            adj[f[i]].update((f[(i+1)%3],f[(i+2)%3]))
    raw = set()
    for tail in product(range(4), repeat=nb-1):
        col = (0,) + tail
        if any(len({col[v] for v in f}) != 3 for f in marked):
            continue  # Exactly the degree-three guard constraints.
        base = [mask(col[u] for u in vs) for vs in adj]
        for extra in product(range(4), repeat=len(marked)):
            m = base.copy()
            for f,c in zip(marked,extra):
                for v in f:
                    m[v] |= 1 << c
            if shape == 2 and m[q].bit_count() < 3:
                continue
            raw.add((4*col[a]+col[b],4*col[A]+col[B],m[a],m[b],m[A],m[B],m[h]))
    return len(raw), {(p,r,*map(satmask,ms)) for p,r,*ms in raw}

tables = []
for t in range(12):
    nr, tab = records(t)
    print("tile",t,"exact mask records",nr,"threshold-equivalent records",len(tab))
    tables.append(tab)

# A cut state remembers rung colors and the incoming tile's two masks.
# Saturation to 15 is exact for any subsequent union tested against 3.
# The separate hub accumulator is saturated by the same rule.
# The three guaranteed skeleton neighbors at an outer rung vertex for
# n>=3 are its inner mate and its two distinct outer-ring neighbors.
anchors = [(6,ma,mb) for ma in (5,15) for mb in (3,6,10,15)]
states = sorted(set(anchors) | {(r,x,y) for tab in tables for p,r,l,k,x,y,h in tab})
idx = {s:i for i,s in enumerate(states)}
N = len(states)
steps = []
for tab in tables:
    buckets = {}
    for p,r,l,k,x,y,h in tab:
        row = buckets.setdefault((p,l,k),{})
        row[h] = row.get(h,0) | (1 << idx[r,x,y])
    rows = []
    for p,ma,mb in states:
        row = {}
        for (u,l,k),d in buckets.items():
            if u == p and (ma|l).bit_count() >= 3 and (mb|k).bit_count() >= 3:
                for h,bs in d.items():
                    row[h] = row.get(h,0) | bs
        rows.append(row)
    steps.append([sum(0 for _ in ())] * (16*N))
    for H in range(16):
        for i,row in enumerate(rows):
            z = 0
            for h,bs in row.items():
                z |= bs << (N * satmask(H|h))
            steps[-1][H*N+i] = z

@lru_cache(maxsize=24000)
def advance(t,f):
    out = 0
    row = steps[t]
    while f:
        bit = f & -f
        out |= row[bit.bit_length()-1]
        f ^= bit
    return out

def minimal(fs):
    kept = []
    for f in sorted(set(fs),key=int.bit_count):
        if not any((g & f) == g for g in kept):
            kept.append(f)
    return kept

# Positive witness transfer: try a common cut contract suggested by the
# witnessed nonzero, distinct first-rung colors. This is NOT a restriction
# on the sector tables, and failure of a contract is not graph UNSAT.
# A block may close when its final rung colors match and both final masks
# dominate the promised incoming masks. This permits concatenating blocks.
print("cut states",N,flush=True)
for anchor in anchors:
    p,ma,mb = anchor
    terminal = sum(1 << (15*N+i) for i,(r,x,y) in enumerate(states)
                   if r == p and (x & ma) == ma and (y & mb) == mb)
    frontier = [1 << idx[anchor]]  # hub initially sees nothing
    stats = []
    for k in range(1,6):
        prev = frontier
        frontier = minimal(advance(t,f) for t in range(12) for f in prev)
        bad = sum(not (f & terminal) for f in frontier)
        stats.append((k,len(frontier),bad))
        if k == 3 and bad:
            break
        if k >= 3 and not bad:
            # Upward closure is invariant if every successor of a minimal
            # frontier contains a current minimal frontier.
            invariant = all(any((g & u) == g for g in frontier)
                            for f in frontier for t in range(12)
                            for u in (advance(t,f),))
            if invariant:
                print("INVARIANT: all lengths >=",k,"anchor",anchor,
                      "(length,minimal frontiers,nonreturning)",stats,flush=True)
                break
        if k >= 4 and bad:
            break
    else:
        print("BLOCK CERTIFICATE: lengths 3,4,5 all return; these generate every n>=3",
              "anchor",anchor,"stats",stats,flush=True)
        break
    print("anchor",anchor,"stats",stats,flush=True)
    if k >= 3 and not bad and invariant:
        break
```
