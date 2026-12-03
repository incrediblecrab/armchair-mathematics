```python
from itertools import combinations_with_replacement, permutations
from collections import Counter
from functools import reduce
from operator import and_, or_
from fractions import Fraction
from math import gcd
from time import monotonic
import numpy as np

start = monotonic()
L = [tuple(sorted((i-q) % 7 for q in (0,1,3))) for i in range(7)]
anchor = L[0]
other = sorted(set(range(7)) - set(anchor))
lm = [sum(1 << j for j in line) for line in L]
coef = Counter()
for s in range(1,128):
    j = reduce(or_, (lm[i] for i in range(7) if s >> i & 1))
    coef[j] += 1 if s.bit_count() & 1 else -1
terms = [(tuple(k for k in range(7) if j >> k & 1), a)
         for j,a in coef.items() if a]
assert len(terms) == 36

def rot(x,k,n):
    return ((x << k) | (x >> (n-k))) & ((1 << n)-1)

def positions(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]

def certify(n,C,t):
    A = [rot(C,k,n) for k in t]
    H = [reduce(and_, (A[j] for j in l)) for l in L]
    pieces = [a*(1 << reduce(and_,(A[j] for j in J)).bit_count()) for J,a in terms]
    holes = set()
    for h in H:
        u = h
        while True:
            holes.add(u)
            if not u: break
            u = (u-1)&h
    assert len(holes) == sum(pieces)
    assert all(any((u|v)&~a == 0 for a in A) for u in H for v in H)
    print("CERTIFICATE:", dict(n=n,C=positions(C),B=positions(((1<<n)-1)^C),
          t=t,H=list(map(positions,H)),N=len(holes),target=1<<C.bit_count(),
          IE_sums=[sum(z for (J,_),z in zip(terms,pieces) if len(J)==r)
                   for r in (3,5,6,7)]), flush=True)

def canonical_C(n):
    full = (1 << n)-1
    seen = bytearray(1 << n)
    for c in range(1,full):
        if seen[c]: continue
        X = positions(c)
        for u in range(1,n):
            if gcd(u,n)==1:
                d = sum(1 << (u*i % n) for i in X)
                for k in range(n):
                    seen[rot(d,k,n)] = 1
        if all(rot(c,k,n)!=c for k in range(1,n)):
            yield c

def anchortypes(n):
    def canonical(z):
        return min(tuple(sorted((k-b)%n for k in z)) for b in z)
    return sorted({canonical((0,a,b)) for a in range(n) for b in range(a,n)}
                  - {(0,0,0)})

def run(n):
    pc = np.frombuffer(bytes(x.bit_count() for x in range(1 << n)), dtype=np.uint8)
    power = np.left_shift(np.int32(1), pc.astype(np.int32))
    quad = np.array(list(combinations_with_replacement(range(n),4)), dtype=np.int32).T
    triples = anchortypes(n)
    layout = [(next(j for j in l if j in anchor),
               tuple(other.index(j) for j in l if j in other)) for l in L[1:]]
    counts = [0]*5
    best, example = Fraction(0), None
    for C in canonical_C(n):
        if monotonic()-start > 248:
            print("PARTIAL n",n,"counts",counts,flush=True)
            return False
        counts[0] += 1
        c = C.bit_count()
        target = 1 << c
        R = np.array([rot(C,k,n) for k in range(n)],dtype=np.int32)
        D = R[quad]
        pairs = [D[p]&D[q] for _,(p,q) in layout]
        for triple in triples:
            h = int(reduce(and_,(R[k] for k in triple)))
            loss = c-h.bit_count()
            if not 1 <= loss <= 2: continue
            p0 = 1 << h.bit_count()
            for order in sorted(set(permutations(triple))):
                counts[1] += 1
                counts[2] += quad.shape[1]
                A0 = dict(zip(anchor,R[list(order)]))
                H = [A0[j]&p for (j,_),p in zip(layout,pairs)]
                P = [power[v] for v in H]
                # Anchor is a largest branch. If it has size c, all
                # branches are contained in it by the common-label property.
                keep = (reduce(np.maximum,P)<=p0) & (sum(P)+p0-6>target)
                keep &= pc[reduce(or_,H,h)]>c
                idx = np.flatnonzero(keep)
                if not idx.size: continue
                counts[3] += idx.size
                A = dict(A0)
                A.update(zip(other,D[:,idx]))
                N = np.zeros(idx.size,dtype=np.int32)
                for J,a in terms:
                    N += a * power[reduce(and_,(A[j] for j in J))]
                z = int(np.argmax(N))
                value = int(N[z])
                counts[4] += int(np.count_nonzero(N == target))
                if value*best.denominator > target*best.numerator:
                    best = Fraction(value,target)
                    t = [None]*7
                    for j,k in zip(anchor,order): t[j]=k
                    for j,k in zip(other,quad[:,idx[z]]): t[j]=int(k)
                    example = (C,t,value,target)
                    if value>target:
                        certify(n,C,t)
                        return False
    print("COMPLETE",n,"primitive_affine_C,anchor_orders,extensions,exact,tie_evals",
          counts,"best_among_exact",str(best) if example else None,
          "example",example,"sec",round(monotonic()-start,1),flush=True)
    return True

# Common translations normalize the anchor triple. Ordering the four
# off-line shifts loses nothing: every permutation of the four off-line
# points permutes their three perfect matchings and so extends to a Fano
# automorphism permuting the anchor. All anchor assignments are tried.
# Periodic C is a repetition; restricting holes to each period block
# injects the family into the product of the smaller-period families.
for n in range(2,19):
    if not run(n): break
```
