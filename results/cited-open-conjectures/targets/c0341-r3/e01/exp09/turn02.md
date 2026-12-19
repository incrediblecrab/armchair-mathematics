```python
from itertools import permutations, combinations, product
from collections import Counter

# Boundary 0,1,...,6,0. A spoke digit is its length; 4 means absent.
# Enumerate single fans and two fans on opposite arcs [0,j], [j,0].
# Both endpoints of the arcs can have spokes to both hubs.
targets = []
for p in (5, 7, 10):
    if p == 10:
        pairs = list(combinations(range(5), 2))
        adj = [[not (set(a) & set(b)) for b in pairs] for a in pairs]
        aut = [tuple(pairs.index(tuple(sorted((s[a], s[b])))) for a,b in pairs)
               for s in permutations(range(5))]
    else:
        adj = [[(b-a) % p in (1,p-1) for b in range(p)] for a in range(p)]
        aut = [tuple((a+d*i)%p for i in range(p)) for a in range(p) for d in (-1,1)]
    R = [[[a == b for b in range(p)] for a in range(p)],adj]
    for l in (2,3):
        R.append([[any(R[-1][a][c] and adj[c][b] for c in range(p))
                   for b in range(p)] for a in range(p)])
    R.append([[True]*p for _ in range(p)])
    ids, reps = {}, []
    def walk(w):
        if len(w) == 7:
            if adj[w[-1]][w[0]] and w not in ids:
                o = len(reps)
                reps.append(w)
                for s in aut:
                    ids[tuple(s[t] for t in w)] = o
            return
        for t in range(p):
            if not w or adj[w[-1]][t]:
                walk(w+(t,))
    walk(())
    targets.append((p,R,reps,ids))
    print("target, labelled boundary walks, orbits",p,len(ids),len(reps),flush=True)

# Block 16*o + t represents assigning color t to a hub in orbit o.
orbits = [(p,R,w) for p,R,reps,ids in targets for w in reps]
low = sum(1<<(16*o) for o in range(len(orbits)))
allbits = sum(((1<<p)-1)<<(16*o) for o,(p,R,w) in enumerate(orbits))
sp = {(i,l):sum(sum((1<<t) for t in range(p) if R[l][w[i]][t])<<(16*o)
                 for o,(p,R,w) in enumerate(orbits))
      for i in range(7) for l in range(1,5)}
def project(h):
    h |= h>>1
    h |= h>>2
    h |= h>>4
    h |= h>>8
    return h & low

# In a valid 7-disk a boundary-to-boundary excursion cannot beat the
# boundary arc of matching parity: otherwise the other arc closes a
# short odd walk. Conversely all simple excursions through these trees
# are checked below, so replacing excursions proves sufficiency too.
def good(i,j,length):
    d = abs(i-j)
    return length >= (d if d%2 == length%2 else 7-d)

def stars(arc):
    for L in product(range(1,5),repeat=len(arc)):
        s = [(i,l) for i,l in zip(arc,L) if l!=4]
        if all(good(i,j,l+m) for (i,l),(j,m) in combinations(s,2)):
            h = allbits
            for i,l in s:
                h &= sp[i,l]
            sig = sum(1<<(4*i+l-1) for i,l in s)
            yield L,s,sig,h

def expand(h,d):
    v = 0
    for o,(p,R,w) in enumerate(orbits):
        b = (h>>(16*o)) & ((1<<p)-1)
        if b:
            if d==4:
                a = (1<<p)-1
            else:
                a = sum(1<<t for t in range(p)
                        if any((b>>u)&1 and R[d][u][t] for u in range(p)))
            v |= a<<(16*o)
    return v

found = {}
counts = Counter()
for L,s,sig,h in stars(range(7)):
    found.setdefault(project(h),("one",L))
    counts["one"] += 1
for j in (1,2,3):
    left, right = tuple(range(j+1)), tuple(range(j,7))+(0,)
    U = list(stars(left))
    V = list(stars(right))
    for d in (1,2,3,4):
        prepared = [(L,sig,expand(h,d)) for L,s,sig,h in V]
        for L,s,sig,h in U:
            forbidden = sum(1<<(4*b+m-1) for b in right for m in (1,2,3)
                            if d<4 and any(not good(a,b,l+d+m) for a,l in s))
            for M,other,z in prepared:
                if not (forbidden & other):
                    counts[j] += 1
                    mask = project(h & z)
                    if mask not in found:
                        found[mask] = (j,L,M,d)
print("eligible labelled templates per fixed cut",dict(counts),
      "joint extension signatures",len(found),flush=True)

offset = 0
for p,R,reps,ids in targets:
    r = len(reps)
    oriented = {}
    for h,template in found.items():
        for rot in range(7):
            for sign in (-1,1):
                m = sum(1<<o for o,w in enumerate(reps)
                        if (h>>(16*(offset+ids[tuple(w[(rot+sign*t)%7]
                                                      for t in range(7))]))) & 1)
                oriented.setdefault(m,(template,rot,sign))
    offset += r
    minimal = [m for m in oriented if not any(z!=m and z&m==z for z in oriented)]
    print("target",p,"oriented signatures",len(oriented),"minimum accepted",
          min(m.bit_count() for m in oriented),"of",r,"minimal masks",
          [(hex(m),oriented[m]) for m in sorted(minimal)[:8]],flush=True)
    if p==7:
        continue
    # Common poles colored 0, every macro rim endpoint colored b.
    # A tile is two disks (which may differ) sharing vertices 1,...,6.
    # With equal poles the very same orbit must work for both disks.
    b = R[1][0].index(True)
    fixed = {w:o for w,o in ids.items() if w[0]==0 and w[1]==w[6]==b}
    F = sum(1<<o for o in set(fixed.values()))
    hard = [(a,bm) for a in minimal for bm in minimal if not (a & bm & F)]
    print("fixed-end shared paths",len(fixed),"orbits",F.bit_count(),
          "minimal ordered disk pairs failing fixed poles and rim",len(hard),
          "of",len(minimal)**2,flush=True)
    if hard:
        a,bm = hard[0]
        print("first obstructed tile",oriented[a],oriented[bm],flush=True)
```
