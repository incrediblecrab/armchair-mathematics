```python
from itertools import combinations
from math import gcd
from random import Random
from collections import Counter
from time import monotonic

# Finite reduction for the neighborhood test, |D|=6, now for COMPOSITE
# orders as well. If the peak nonzero overlap is <=3, a strict winner
# needs >=3 witnesses per hole, so holes have size <=3. With a pair
# but no triple, three blocks cover at most 3*22-2*4=58 holes. A triple
# anchors three blocks, each with <=5 eligible triples (30 total overlap
# incidences, and each eligible triple uses two other size-3 overlaps).
# Bound: 3*(1+6+15+5)-2*8=65. For equality all 15 pairs of one block
# must be eligible, so every nonzero difference of D occurs exactly
# three times and |D-D|=11. The three anchor blocks lie in x+(D-D)
# for x in the triple; their singleton contribution is <=11, not 12.
# Thus the only cases needing computation have an overlap >=4.
#
# For ANY ambient order, normalize 0=d0<...<d5 and use coordinates
# x_i=d_i/m on R/Z. Keep all equalities between triple sums, with
# their original integer winding numbers. Also keep the weak ordering
# of the six consecutive circular gaps. This is a bounded rational
# polytope; maximize the smallest gap and take an optimal vertex.
# All gaps there are positive. Active boundary rows therefore only
# equate two gaps. The vertex preserves every triple-sum relation
# and all six labels remain distinct. Two independent rows can be
# chosen first from three edges of a repeated displacement: the rows
# v1-v0,v2-v0 are independent (three distinct directed edges of one
# displacement contain at most one cycle, whose flow has nonzero
# coefficient sum). Complete to five independent active rows. Each
# extra row is a sum of <=3 incidence rows, including gap equalities.
# Expanding the first two differences leaves only three terms, so
# total unimodularity of incidence matrices bounds |det| by 3*3^3=81.
# By Cramer's rule this gives a model in some cyclic group of order
# <=81. The induced map on K=D-D is well-defined and takes each block
# trace injectively into a model block, by the triple-sum identities.
# Extra coincidences OUTSIDE a common block do not affect a family.
# An overlap >=4 persists because the six model labels are distinct.

def bits(v):
    while v:
        z = v & -v
        yield z.bit_length()-1
        v ^= z

def rot(v,t,n):
    return ((v << t) | (v >> (n-t))) & ((1 << n)-1)

def candidates(n):
    masks = set()
    for g in range(1,n):
        if n % g:
            continue
        h = n//g  # normalize the displacement to g by a unit
        run = {j:[sum(1 << ((s+i*g)%n) for i in range(j)) for s in range(n)]
               for j in range(1,min(6,h)+1)}
        for f in range(6//h+1):
            rem = 6-f*h
            patterns = ([()] if rem == 0 else
                        ([(rem,)] if rem < h else []) +
                        [(rem-j,j) for j in range(1,rem//2+1) if rem-j < h])
            if not patterns:
                continue
            # At most two noncyclic runs: a full cycle costs no missing
            # edges, and each open run costs one. Center a full cycle if
            # present, otherwise center a longest open run.
            anchors = (combinations(range(1,g),f-1) if f else [()])
            for others in anchors:
                fixed = (run[h][0] | sum(run[h][s] for s in others)) if f else 0
                for pat in patterns:
                    if not pat:
                        masks.add(fixed)
                        continue
                    a = pat[0]
                    for s in (range(n) if f else (0,)):
                        M = run[a][s]
                        if fixed & M:
                            continue
                        V = fixed | M
                        if len(pat) == 1:
                            masks.add(V)
                            continue
                        b = pat[1]
                        first = s+1 if f and a==b else 0
                        for N in run[b][first:]:
                            if not (V & N):
                                masks.add(V | N)
    return masks

def orbit0(n,D,units):
    pts = list(bits(D))
    images = set()
    for a in units:
        V = [(a*x)%n for x in pts]
        A = sum(1 << x for x in V)
        images.update(rot(A,(-x)%n,n) for x in V)
    return images

FULL = (1 << 64)-1
swaps = [(1 << j,FULL//((1 << (1 << j))+1)) for j in range(6)]
def perm(span,x):
    for j in bits(x):
        k,low = swaps[j]
        span = ((span & low) << k) | ((span >> k) & low)
    return span

def local(n,D):
    pts = list(bits(D))
    K = sorted({(x-y)%n for x in pts for y in pts})
    ks = set(K)
    traces = {tuple(sorted(v for x in pts if (v := (x+t)%n) in ks))
              for t in range(n)} - {()}
    at = {x:[] for x in K}
    for i,T in enumerate(sorted(traces)):
        for x in T:
            at[x].append(i)
    order = K.copy()
    rng = Random((D << 8)+n)
    for trial in range(1,129):
        if trial > 1:
            rng.shuffle(order)
        span = [1]*len(traces)
        cols = {}
        for x in order:
            bad = 1
            for i in at[x]:
                bad |= span[i]
            free = FULL ^ bad
            if not free:
                break
            if trial > 1:
                k = rng.randrange(64)
                free = ((free >> k) << k) or free
            v = (free & -free).bit_length()-1
            cols[x] = v
            for i in at[x]:
                span[i] |= perm(span[i],v)
        else:
            # Independent verification from the original shifted six
            # residues by Gaussian elimination, not the span bitsets.
            for t in range(n):
                basis = {}
                for x in pts:
                    y = (x+t)%n
                    if y not in ks:
                        continue
                    v = cols[y]
                    while v and v.bit_length() in basis:
                        v ^= basis[v.bit_length()]
                    assert v
                    basis[v.bit_length()] = v
            return trial,sorted(cols.items())
    return 0,[]

start = monotonic()
tot = Counter()
for n in range(6,82):
    units = [a for a in range(1,n) if gcd(n,a)==1]
    pool = candidates(n)
    if n <= 17:
        literal = {sum(1 << x for x in pts) for pts in combinations(range(n),6)}
        literal = {D for D in literal
                   if any((D & rot(D,t,n)).bit_count() >= 4 for t in range(1,n))}
    stats = Counter()
    failures = []
    hardest = None
    while pool:
        D = pool.pop()
        assert D.bit_count()==6 and D & 1
        assert any((D & rot(D,t,n)).bit_count() >= 4 for t in range(1,n))
        orbit = orbit0(n,D,units)
        pool.difference_update(orbit)
        assert n*len(orbit)%6==0
        labelled = n*len(orbit)//6
        if n <= 17:
            images = {rot(V,t,n) for V in orbit for t in range(n)}
            assert len(images)==labelled and images <= literal
            literal.difference_update(images)
        trial,cols = local(n,D)
        stats["classes"] += 1
        stats["labelled"] += labelled
        if trial:
            stats["certified"] += 1
            if hardest is None or trial > hardest[0]:
                hardest = (trial,list(bits(D)),cols)
        else:
            failures.append(list(bits(D)))
    if n <= 17:
        assert not literal
    tot.update(stats)
    print("n",n,dict(stats),"max tries",hardest[0] if hardest else 0,
          "unresolved",failures,flush=True)
    if n in (48,81):
        print("sample local XOR certificate",n,hardest,flush=True)
    if monotonic()-start > 240 and n < 81:
        print("stopping after complete n",n,"subtotal",dict(tot),flush=True)
        break
else:
    print("complete through 81",dict(tot),flush=True)
```
