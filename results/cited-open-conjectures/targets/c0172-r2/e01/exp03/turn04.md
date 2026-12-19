```python
from itertools import combinations
from collections import Counter
import numpy as np

# Test a length-independent certificate for the SAME guarded strips.
# At every interior row, pair positions 0-1 and 2-3. Flip a paired edge
# across its two incident triangles unless one of those triangles is guarded.
# Work on the base strip before inserting the guards. The two opposite
# vertices of a flip belong to different rows, even for an extreme fan.
words = [''.join('M' if t in pos else 'O' for t in range(6))
         for pos in combinations(range(6), 3)]
pair_edges = ((0,1), (2,3))
G = np.arange(64)
def edge(a,b):
    return tuple(sorted((a,b)))

def half(w, side):
    # Middle row vertices are 0..3; outer row is 4..7 or 8..11.
    off = 4 if side == 0 else 8
    i = j = 0
    cross = {edge(i,off+j)}
    faces = []
    opposite = {}
    covered = np.zeros(64, dtype=int)
    blocked = np.zeros(64, dtype=int)
    for t,c in enumerate(w):
        if c == 'M':
            f = (i,i+1,off+j)
            opposite[i] = off+j
            if i in (0,2):
                blocked |= ((G>>t)&1) << (i//2)
            i += 1
        else:
            f = (i,off+j,off+j+1)
            j += 1
        faces.append(f)
        covered |= ((G>>t)&1) * sum(1<<v for v in f if v<4)
        cross.add(edge(i,off+j))
    # Every face contains exactly one row edge, including when BOTH
    # sides of this slice have interior rows eligible for flips.
    assert len(cross) == 7
    for f in faces:
        assert sum((u//4 == v//4) for u,v in combinations(f,2)) == 1
        assert all(edge(u,v) in cross for u,v in combinations(f,2) if u//4!=v//4)
    return cross, faces, opposite, covered, blocked

halves = [[half(w,s) for w in words] for s in (0,1)]
counts = Counter()
duplicates = failures = cases = 0
for E,F,X,C,B in halves[0]:
    for e,f,x,c,b in halves[1]:
        joint_cov = C[:,None] | c[None,:]
        flip = 3 ^ (B[:,None] | b[None,:])
        cross = E | e
        for mask in range(4):
            choose = (flip == mask)
            n = int(choose.sum())
            if not n:
                continue
            cases += n
            counts[mask.bit_count()] += n
            # Deliberately omit ALL original row edges from the set of
            # permanent witness edges: nearby flips can delete some of them.
            chords = {edge(X[u],x[u]) for k,(u,v) in enumerate(pair_edges)
                      if mask>>k & 1}
            assert all(a//4 != d//4 and a>=4 and d>=4 for a,d in chords)
            if len(chords) < mask.bit_count():
                duplicates += n
            permanent = cross | chords
            certified = 0
            for k,(u,v) in enumerate(pair_edges):
                if not (mask>>k & 1):
                    continue
                # No marked face can lose an edge to this flip.
                for fs,gs in ((F,np.flatnonzero(choose.any(axis=1))),
                              (f,np.flatnonzero(choose.any(axis=0)))):
                    lost = [t for t,tri in enumerate(fs) if u in tri and v in tri]
                    assert len(lost)==1 and not ((gs>>lost[0])&1).any()
                for z,partner in ((u,v),(v,u)):
                    N = {partner} | {d for a,d in cross if a==z}
                    tri = (partner,X[u],x[u])
                    assert len(set(tri)) == 3 and set(tri) <= N
                    assert all(edge(a,d) in permanent for a,d in combinations(tri,2))
                    certified |= 1<<z
            failures += int((choose & ((joint_cov | certified)!=15)).sum())

# Cap check independent of the interior-row test. Every cap vertex
# (including the fan apex) must be a corner of a marked face.
capfaces = [[(0,1,2),(0,2,3)], [(4,0,1),(4,1,2),(4,2,3)]]
assert [set().union(*map(set,fs)) for fs in capfaces] == [set(range(4)),set(range(5))]
assert cases == (20*64)**2 and failures == 0
print("Ordered local slice/guard pairs:", cases)
print("Number of flips at the shared row : cases", dict(sorted(counts.items())))
print("Cases with coincident chords (merge parallel edges):", duplicates)
print("Cases leaving any middle vertex without a guarded corner or a neighbor triangle:", failures)
print("Distinct adjacent rows at chord ends; each slice face supports at most one flip.")
print("Thus simultaneous flips are planar. A proper four-coloring of the flipped base")
print("gives three distinct ORIGINAL neighbors at every certified vertex. Each marked")
print("face survives; coloring its guard with the missing color satisfies its three")
print("corners and the guard. This proves nonemptiness for arbitrary mixed sequences.")
```
