```python
import itertools as it
import time
from collections import defaultdict
import numpy as np

ROOTS = [
    ("444445566", "03 04 05 06 07 08 12 14 15 16 17 18 23 24 28 34 38 45 56 67 78",
     (0,1,4,7), (5,6), (2,3,8)),
    ("444455556", "04 05 06 07 08 12 13 15 16 17 18 23 24 25 34 38 45 48 56 67 78",
     (0,1,5,8), (6,7), (2,3,4)),
    ("444555555", "04 05 06 07 08 12 13 16 17 18 23 24 25 26 34 38 45 48 56 67 78",
     (0,1,6,8), (7,), (2,3,4,5)),
]
colors = [sum(1 << x for x in t) for t in it.combinations(range(5), 2)]
perms = []
for pi in it.permutations(range(5)):
    perms.append(tuple(colors.index(sum(1 << pi[x] for x in range(5) if c >> x & 1))
                       for c in colors))
orbits = []
seen = set()
for t in it.product(range(10), repeat=4):
    if t not in seen:
        orbits.append(t)
        seen.update(tuple(p[i] for i in t) for p in perms)
assert len(orbits) == 107
dist = np.array([[2-(a & b).bit_count() for b in colors] for a in colors], dtype=np.int32)
def bits(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")
def edge(x,y):
    return (min(x,y), max(x,y))

# All short odd cycles other than a gadget's own 7-cycle use a simple
# branch cycle of length 3, 4 or 5. Generate its forbidden words directly.
badwords = {}
for k in (3,4,5):
    badwords[k] = [w for w in it.product(range(3), repeat=k)
                   if any(sum(L) in (3,5) for L in it.product(
                       *[(2*(d+1), 7-2*(d+1)) for d in w]))]

def patch(E, S, V):
    seam = list(it.combinations(S, 2))
    priv = [e for e in E if e[0] in V or e[1] in V]
    p = len(priv)
    n = 3**p
    ix = np.arange(n, dtype=np.int32)
    digit = [[bits(ix // (3**i) % 3 == d) for d in range(3)] for i in range(p)]
    all_ix = (1 << n)-1
    # reach[o] is a bitset indexed by every private-edge labeling. It
    # certifies extendability of this actual orbit of four branch 2-sets.
    assignments = np.array(list(it.product(range(10), repeat=len(V))), dtype=np.int32)
    val = {v: assignments[:,j] for j,v in enumerate(V)}
    reach = []
    nonzero = [d[1] | d[2] for d in digit]
    for o in orbits:
        val.update(zip(S,o))
        code = sum((3**j)*dist[val[a],val[b]] for j,(a,b) in enumerate(priv))
        flags = np.zeros(n, dtype=np.bool_)
        flags[code] = True
        b = bits(flags)
        # j=2-overlap permits d-1=j, or d-1=j-1 if j>0.
        for j in range(p):
            b |= (b & nonzero[j]) >> (3**j)
        reach.append(b)

    # Complete the separator just for parity filtering. These artificial
    # edges will NOT constrain the separator's colors.
    edges = seam + priv
    ei = {e:i for i,e in enumerate(edges)}
    nodes = tuple(S)+tuple(V)
    forb = defaultdict(int)
    for k in (3,4,5):
        for cyc in it.permutations(nodes,k):
            if cyc[0] != min(cyc) or cyc[1] > cyc[-1]:
                continue
            ce = [ei.get(edge(cyc[i-1],cyc[i])) for i in range(k)]
            if None in ce:
                continue
            for w in badwords[k]:
                key = tuple(sorted((i,d) for i,d in zip(ce,w) if i<6))
                m = all_ix
                for i,d in zip(ce,w):
                    if i>=6:
                        m &= digit[i-6][d]
                forb[key] |= m
    base = all_ix ^ forb.pop((),0)
    rules = [(key,mask & base) for key,mask in forb.items() if mask & base]
    def valid(sd):
        invalid = 0
        for key,mask in rules:
            if all(sd[i]==d for i,d in key):
                invalid |= mask
        return base ^ invalid
    return priv, reach, valid

def setbits(b):
    while b:
        h = b & -b
        yield h.bit_length()-1
        b ^= h

for name, text, S, small, big in ROOTS:
    start = time.monotonic()
    E = [tuple(map(int,e)) for e in text.split()]
    seam = list(it.combinations(S,2))
    real = [i for i,e in enumerate(seam) if e in E]
    assert len(real)==4
    pe, pr, pv = patch(E,S,small)
    qe, qr, qv = patch(E,S,big)
    assert set(pe) | set(qe) | {seam[i] for i in real} == set(E)
    profiles = [sum(((r >> i)&1) << o for o,r in enumerate(pr))
                for i in range(3**len(pe))]
    seam_allow = []
    for a,b in seam:
        A,B = S.index(a),S.index(b)
        seam_allow.append([sum(1 << i for i,o in enumerate(orbits)
                               if d <= dist[o[A],o[B]] <= d+1) for d in range(3)])
    # Keep only integer masks throughout. The large-side union checks
    # all private labelings simultaneously; cache repeated separator masks.
    union_cache = {}
    counts = [0,0,0,0]
    failure = None
    for sd in it.product(range(3), repeat=6):
        l = pv(sd)
        if not l:
            continue
        r = qv(sd)
        if not r:
            continue
        counts[0] += 1
        counts[1] += l.bit_count()*r.bit_count()
        Q = (1 << len(orbits))-1
        for i in real:
            Q &= seam_allow[i][sd[i]]
        reps = {}
        for i in setbits(l):
            reps.setdefault(profiles[i] & Q,i)
        mins = []
        for m in sorted(reps,key=int.bit_count):
            if not any((h & m)==h for h in mins):
                mins.append(m)
        counts[2] += len(mins)
        for m in mins:
            if m not in union_cache:
                u = 0
                for o in setbits(m):
                    u |= qr[o]
                union_cache[m] = u
            miss = r & ~union_cache[m]
            if miss:
                counts[3] += 1
                if failure is None:
                    i = reps[m]
                    j = (miss & -miss).bit_length()-1
                    labels = {seam[t]:sd[t]+1 for t in real}
                    labels.update({e:1+i//3**t%3 for t,e in enumerate(pe)})
                    labels.update({e:1+j//3**t%3 for t,e in enumerate(qe)})
                    failure = ("".join(str(labels[e]) for e in E), sd, m.bit_count())
        if len(union_cache) > 160 and len(qe)>10:
            union_cache.clear()
    print(name, "seam_completions, completion_counted_labelings, minimal_masks_checked, failed_masks",
          counts, "first_failed_5:2", failure, "seconds", round(time.monotonic()-start,2), flush=True)
```
