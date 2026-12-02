```python
from itertools import product
from collections import Counter
import numpy as np

# Check the cap directly, including its bridge to an external vertex.
cap_edges = [(i,j) for i in range(3) for j in range(3,6) if (i,j)!=(0,3)]
cap_edges += [(0,6),(3,6),(6,7)]
cap = Counter()
for colors in product((-1,1), repeat=8):
    deg = [0]*8
    for u,v in cap_edges:
        if colors[u] == colors[v]:
            deg[u] += 1
            deg[v] += 1
    if max(deg[:7]) <= 1:
        cap[colors[7], colors[6], sum(colors[:7])] += 1
print("cap (external sign, port sign, D): multiplicity", sorted(cap.items()))
assert cap == Counter({(1,-1,-1):2, (-1,1,1):2})
empty = {1+sum(x) for x in product([d for e,p,d in cap if e==1], repeat=3)}
print("black hub, three empty arms:", sorted(empty))

# Outer edges O_i=(i,i+1 mod 5), inner I_i=(5+i,5+(i+2 mod 5)),
# spokes S_i=(i,5+i). Optional mask bits 0..4 are S_0..S_4.
# For the deleted-O_4 tile, bits 5..8 are O_0..O_3; 9..13 are I_0..I_4.
ORD, MASK = -1, -2
def geometry(kind):
    E = []
    for i in range(5):
        j = (i+1)%5
        if kind == "midports":
            if i in (0,2):
                p = 10 + i//2
                E.extend([(i,p,ORD),(p,j,ORD)])
            else:
                E.append((i,j,MASK))
        elif i != 4:
            E.append((i,j,5+i if kind=="general" else ORD))
        E.append((i,5+i,i))
        E.append((5+i,5+(i+2)%5,9+i if kind=="general" else ORD))
    if kind=="midports":
        return E, 12, 10, 11, 5
    return E, 10, 0, 4, (14 if kind=="general" else 5)

# Enumerate all original-vertex colorings. A DP key is the set of occupied
# same-color slots on live vertices; its value is a bitset of feasible masks.
# Thus union never combines slot choices belonging to different masks.
def tables(kind):
    E,n,L,R,k = geometry(kind)
    nm = 1<<k
    universe = (1<<nm)-1
    ids = np.arange(nm)
    option = [int.from_bytes(np.packbits((ids>>j)&1,bitorder="little").tobytes(),
                             "little") for j in range(k)]
    live = (1<<L)|(1<<R)
    steps = []
    for u,v,j in reversed(E):
        masked = 0 if j==ORD else universe if j==MASK else option[j]
        steps.append((1<<u,1<<v,live,universe^masked,masked))
        live |= (1<<u)|(1<<v)
    steps.reverse()

    # Each table has 16 boundary pairs and 13 possible even sums -12..12.
    # A boundary state is 2*color + reserved, with W=0, B=1:
    # reserved=1 requires a free slot for the external edge.
    features = [0]*(16*13)
    for c in range(1<<n):
        if c & (1<<L):
            continue  # restore color reversal below
        dp = {0:universe}
        for u,v,keep,om,mm in steps:
            same = bool(c&u)==bool(c&v)
            nxt = {}
            for occ,bits in dp.items():
                a = bits & om
                if a and (not same or not occ&(u|v)):
                    dest = ((occ|u|v) if same else occ)&keep
                    nxt[dest] = nxt.get(dest,0)|a
                a = bits & mm
                if not a:
                    continue
                if same:
                    dest = occ&keep
                    nxt[dest] = nxt.get(dest,0)|a
                else:
                    for h in (u,v):
                        if not occ&h:
                            dest = (occ|h)&keep
                            nxt[dest] = nxt.get(dest,0)|a
            dp = nxt
            if not dp:
                break
        d = 2*c.bit_count()-n
        rc = (c>>R)&1
        for occ,bits in dp.items():
            for rl,rr in product(range(2),repeat=2):
                if (rl and occ&(1<<L)) or (rr and occ&(1<<R)):
                    continue
                for flip in range(2):
                    s = 2*flip+rl
                    t = 2*(rc^flip)+rr
                    z = -d if flip else d
                    features[(4*s+t)*13+(z+12)//2] |= bits

    rows = np.array([np.frombuffer(b.to_bytes((nm+7)//8,"little"),dtype=np.uint8)
                     for b in features])
    by_mask = np.unpackbits(rows,axis=1,bitorder="little")[:,:nm].T
    return [int.from_bytes(row.tobytes(),"little")
            for row in np.packbits(by_mask,axis=1,bitorder="little")]

reps = {}
def minimal(ts):
    ans = []
    for t in sorted(set(ts), key=lambda x:(x.bit_count(),x)):
        if not any((s&t)==s for s in ans):
            ans.append(t)
    return ans

for kind in ("spokes","general","midports"):
    ts = tables(kind)
    if kind=="spokes":
        spoke_tables = ts
    if kind=="general":
        assert ts[:32] == spoke_tables
    for m,t in enumerate(ts):
        reps.setdefault(t,(kind,m))
    mins = minimal(ts)
    print(kind, "masks",len(ts),"distinct tables",len(set(ts)),
          "inclusion-minimal",len(mins),"table sizes", (min(t.bit_count() for t in ts),
                                                        max(t.bit_count() for t in ts)))
mins = minimal(reps)
print("union distinct",len(reps),"union inclusion-minimal",len(mins))
print("Minimal full tables, encoded by bit ((4*s+t)*13+(D+12)//2):")
for t in mins[:150]:
    print(*reps[t],hex(t))
```
