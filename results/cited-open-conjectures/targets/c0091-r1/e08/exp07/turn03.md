```python
from itertools import product
from collections import Counter
from functools import lru_cache
from time import monotonic

# Try to prove that a strip of THREE columns repairs every odd-width torus.
# The regular columns at its left and right expose opposite palettes.
# A symbol comprises the three flips and the two exterior port colours.
# A cut state gives (north below, south above) in each of the three columns.
P = range(4)
pairs = [(a,b) for a,b in product(P,repeat=2) if a != b]
states = list(product(pairs,repeat=3))
ix = {s:i for i,s in enumerate(states)}
symbols = list(product(range(2),repeat=5))
def build(sym):
    f,g,h,l,r = sym
    left = [1-f, 3-g, 5-h]
    right = [f,2+g,4+h]
    rows = [0]*len(states)
    cols = [0]*len(states)
    for cell in states:
        c = sum(cell,())
        if c[left[0]] < 2 or c[right[2]] >= 2:
            continue
        if any(c[right[j]] == c[left[j+1]] for j in (0,1)):
            continue
        H = [None]*6
        H[left[0]],H[right[2]] = l,2+r
        for j in (0,1):
            a,b = right[j],left[j+1]
            H[a],H[b] = c[b],c[a]
        opt = [[z for z in P if z!=c[i] and len({c[i^1],H[i],z})==2]
               for i in range(6)]
        A = [ix[tuple((v,c[2*j]) for j,v in enumerate(t))]
             for t in product(*opt[::2])]
        B = [ix[tuple((c[2*j+1],v) for j,v in enumerate(t))]
             for t in product(*opt[1::2])]
        aa,bb = sum(1<<v for v in A),sum(1<<v for v in B)
        for a in A:
            rows[a] |= bb
        for b in B:
            cols[b] |= aa
    return tuple(rows),tuple(cols)

rels = [build(s) for s in symbols]
print("3-column rows: transitions per symbol",
      sorted(Counter(sum(v.bit_count() for v in A) for A,B in rels).items()),
      flush=True)
matrices = [A for A,B in rels] + [B for A,B in rels]
@lru_cache(maxsize=60000)
def image(s,t):
    A = matrices[t]
    z = 0
    while s:
        b = s & -s
        z |= A[b.bit_length()-1]
        s ^= b
    return z

# Inclusion-minimal images suffice for universal tests: all transition
# maps preserve inclusion, and two reachable sets intersect monotonically.
def advance(F,direction):
    Z = set()
    for s in F:
        for t in range(direction,direction+32):
            z = image(s,t)
            if not z:
                return (0,)
            Z.add(z)
    keep = []
    for z in sorted(Z,key=int.bit_count):
        if not any((u&z)==u for u in keep):
            keep.append(z)
    return tuple(keep)

# At a cut that works for EVERY word, either triangle of a boundary column
# may face the exterior. Thus both cut colours there avoid its palette.
# Independent swaps within the two palettes normalize the boundary pairs.
anchors = [ix[((2,3),p,(0,1))] for p in pairs]
deadline = monotonic()+227
for a in anchors:
    sides = [[(1<<a,)],[(1<<a,)]]
    good = []
    stopped = None
    for d in range(1,9):
        if monotonic()>deadline or any(len(side[-1])>1200 for side in sides):
            stopped = "resource cap"
            break
        for side,offset in zip(sides,(0,32)):
            side.append(advance(side[-1],offset))
        if any(side[-1]==(0,) for side in sides):
            stopped = "some prefix or suffix has no path at this anchor"
            break
        for m,n in ((d-1,d),(d,d)):
            if all(x&y for x in sides[0][m] for y in sides[1][n]):
                good.append(m+n)
        if any(k+1 in good for k in good):
            stopped = "consecutive universally repairable block lengths"
            break
        if sides[0][-1]==sides[0][-2] and sides[1][-1]==sides[1][-2]:
            stopped = "fixed point"
            break
    print("anchor",states[a],"forward/backward minima",
          [tuple(len(t) for t in s) for s in sides],"universal return lengths",good,
          "stop",stopped,flush=True)
    if any(k+1 in good for k in good) or monotonic()>deadline:
        break
```
