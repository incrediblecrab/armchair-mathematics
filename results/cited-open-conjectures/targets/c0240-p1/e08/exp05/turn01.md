```python
from collections import Counter
import numpy as np

F = (0, 1, 3)
lines = [tuple((j-a) % 7 for a in F) for j in range(7)]
assert all(set(q) & set(r) for q in lines for r in lines)
G = {(x,y) for x in range(7) for y in range(4)}
D0 = {(x,y) for x,y in G if y in (0,2) or (y == 1 and x in F)}
FULL = (1 << 28) - 1
STAR = 1 << 17

def blocks(D):
    return [sum(1 << ((x+i)%7 + 7*((y+j)%4)) for x,y in D)
            for j in range(4) for i in range(7)]

def linebits(parity, e):
    return [sum(1 << (i + 7*(parity + 2*((e >> i) & 1))) for i in q)
            for q in lines]

def baseline():
    b = blocks(D0)
    cubes = [b[i] & b[j] & b[k] for i,j,k in lines]
    terms = [(FULL, -1)]
    for c in cubes:
        terms += [(v & c, -w) for v,w in terms]
    return sum(w * (1 << v.bit_count()) for v,w in terms[1:])

def types(D):
    b = blocks(D)
    col = [sum(1 << t for t,B in enumerate(b) if B >> x & 1)
           for x in range(28)]
    masks, weights = [], []
    for B in b:
        a = np.array([FULL], dtype=np.uint32)
        for x in range(28):
            if B >> x & 1:
                a = np.concatenate((a, a & col[x]))
        m,w = np.unique(a, return_counts=True)
        assert int(w.sum()) == STAR
        masks.append(m)
        weights.append(w)
    m,idx = np.unique(np.concatenate(masks), return_index=True)
    w = np.concatenate(weights)[idx]
    assert sum(int(v)*int(q).bit_count() for q,v in zip(m,w)) == 28*STAR
    return m,w

print("unperturbed equal-height |R|:", baseline(), flush=True)
assert baseline() == STAR
total = Counter()
for z in sorted(G-D0, key=lambda a:(a[1],a[0])):
    m,w = types((D0-{(0,2)}) | {z})
    inside = (m & 1) != 0
    a,aw = m[inside],w[inside]
    l,lw = m[~inside],w[~inside]
    private = int(aw[a == 1].sum())
    # Retain exact conflict edges to right classes with <=2 placements.
    # Their weighted degrees are lower bounds on full conflict degrees.
    deg = np.full(l.size, private, dtype=np.int64)
    for q,c in zip(a,aw):
        if int(q).bit_count() == 2:
            deg += ((l & q) == 0) * c
    order = np.argsort(deg, kind="stable")
    l,lw,deg = l[order],lw[order],deg[order]
    counts = Counter()
    rrange, orange, failures = [], [], []
    for p in (0,1):
        for e in range(128):
            # Translate the whole trade by -s to put its star at D.
            # Horizontal translations permute the seven Fano lines; shifting
            # vertically by two complements all seven independent height bits.
            qs = linebits(p,e)
            left = np.zeros(l.size, dtype=bool)
            right = np.zeros(a.size, dtype=bool)
            for q in qs:
                left |= (l & q) == q
                right |= (a & q) == q
            out = int(lw[left].sum())
            rrange.append(out + int(aw[right].sum()))
            orange.append(out)
            if out <= private:
                counts["private_flow"] += 1
                continue
            # Process left mask classes in increasing degree. If each class's
            # neighborhood has capacity >= cumulative demand through it, it
            # can be routed even after any routing of the earlier classes.
            slack = int((deg[left] - np.cumsum(lw[left])).min())
            if slack >= 0:
                counts["degree_flow"] += 1
            else:
                counts["unresolved"] += 1
                failures.append((p,e,out,slack))
    total.update(counts)
    print("added",z,"private",private,"|R|",(min(rrange),max(rrange)),
          "outside",(min(orange),max(orange)),dict(counts),
          "first unresolved",failures[:3],flush=True)
print("normalized totals",dict(total),"labelled multiplicity",14)
```
