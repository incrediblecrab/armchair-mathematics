```python
# Extract a reproducible positive certificate for the closed arm invariant.
# Look for a tile coloring with white left port and equally many black and
# white vertices OFF the two ports (capped midpoints cancel their caps).
# Such a tile preserves arm sum -1 using only bichromatic bridges.
from itertools import combinations

def geometry(kind):
    # tag -2: always capped; -1: ordinary; otherwise: optional mask bit.
    E = []
    for i in range(5):
        j = (i+1)%5
        if kind == "midports":
            if i in (0,2):
                p = 10+i//2
                E.extend([(i,p,-1),(p,j,-1)])
            else:
                E.append((i,j,-2))
        elif i != 4:
            E.append((i,j,5+i))
        E.append((i,5+i,i))
        E.append((5+i,5+(i+2)%5,9+i if kind=="general" else -1))
    return (E,10,0,4,14) if kind=="general" else (E,12,10,11,5)

def slot_constraints(edges):
    # A masked unequal edge must be matched to an endpoint. In each
    # connected component this is possible exactly when a tree has at
    # most one blocked vertex, or a unicyclic component has none.
    # Orient a tree away from its blocked vertex (any root if none);
    # orient a cycle cyclically and its attached trees away from it.
    comps = []
    for edge in edges:
        vs, ne = edge, 1
        rest = []
        for s,e in comps:
            if vs & s:
                vs |= s
                ne += e
            else:
                rest.append((s,e))
        comps = rest + [(vs,ne)]
    cyclic, trees = 0, []
    for s,e in comps:
        if e > s.bit_count():
            return None
        if e == s.bit_count():
            cyclic |= s
        else:
            assert e == s.bit_count()-1
            trees.append(s)
    return cyclic,trees

def coverage(E,k,c):
    eq = [(0,0)]  # mask bits, vertices blocked by ordinary equal edges
    un = [(0,())] # mask bits, masked unequal edges
    for u,v,j in E:
        edge = (1<<u)|(1<<v)
        b = 1<<j if j>=0 else 0
        if (c & edge).bit_count() != 1:
            eq = ([(m|b,s) for m,s in eq] if j!=-1 else []) + (
                  [(m,s|edge) for m,s in eq if not s&edge] if j!=-2 else [])
        else:
            un = ([(m|b,es+(edge,)) for m,es in un] if j!=-1 else []) + (
                  un if j!=-2 else [])
    out = bytearray((1<<k)//8)
    for m,es in un:
        req = slot_constraints(es)
        if req is None:
            continue
        cyc,trees = req
        for a,s in eq:
            if cyc&s or any((t&s).bit_count()>1 for t in trees):
                continue
            h = a|m
            out[h//8] |= 1<<(h%8)
    return int.from_bytes(out,"little")

def summarize(label,k,covers,R):
    allm = (1<<(1<<k))-1
    ports = [0,0]
    for c,ms in covers.items():
        ports[(c>>R)&1] |= ms & allm
    print(label, "mask counts by possible right colors:",
          {"W only":(ports[0]&~ports[1]).bit_count(),
           "B only":(ports[1]&~ports[0]).bit_count(),
           "both":(ports[0]&ports[1]).bit_count(),
           "neither":(allm&~(ports[0]|ports[1])).bit_count()})
    remaining = allm
    cert = []
    while remaining:
        c = max(covers,key=lambda c:((covers[c]&remaining).bit_count(),-c))
        hits = (covers[c]&remaining).bit_count()
        assert hits
        cert.append((hex(c),hits))
        remaining &= ~covers[c]
    print(label, "certificate (black vertex bitmask, newly covered masks):",cert)

for kind in ("general","midports"):
    E,n,L,R,k = geometry(kind)
    others = sorted(set(range(n))-{L,R})
    covers = {}
    for blacks in combinations(others,len(others)//2):
        x = sum(1<<v for v in blacks)
        for c in (x,x|(1<<R)):
            covers[c] = coverage(E,k,c)
    if kind=="general":
        summarize("spokes",5,covers,R)
    summarize(kind,k,covers,R)
```
