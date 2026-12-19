```python
from itertools import combinations, product
from collections import Counter
from math import gcd, comb

# Check the two fiber decompositions on the actual three-bit alphabet.
words = range(8)
parity = lambda x: x.bit_count() % 2
coset = lambda x: min(x, x ^ 7)
for key in (parity, coset):
    print("fiber partition:", key.__name__,
          sorted(Counter(key(x) for x in words).values()),
          "minimum within-class distance:",
          min((x ^ y).bit_count() for x, y in combinations(words, 2)
              if key(x) == key(y)))

# For (2,1,2), r_h=r_{-h}=7. If all other r_s<=5, their sum
# is 76. Convexity maximizes each binomial-tail sum at 15 fives
# and a one. A family containing no pair has <=1+|D-D| holes
# after downward closure and anchoring a singleton at zero.
tail = lambda r, j: sum(comb(r, i) for i in range(j, r+1))
I3 = 2*tail(7, 3) + 15*tail(5, 3) + tail(1, 3)
print("off-vertical <=5:", I3,
      [k*(56 + I3//(k-1)) for k in range(2, 8)])

# A surviving nonvertical overlap >=6 in an odd quotient requires
# >=3 distinct directed fiber pairs with the same displacement:
# only one pair can be full-to-full. Writing their incidence rows
# u,v,w, two independent quotient relations are v-u,w-u.
# Their wedge has only three root-pair terms. Every other shift-label
# relation is a sum of <=3 roots; root minors are 0,+1,-1. Thus an
# independent r-row minor extending these two rows has magnitude
# <=3*3**(r-2)<=27. This bounds the torsion order AFTER quotienting
# by h. Screen every odd cyclic core of order 3q, q<=27, rather
# than presuming any individual Smith presentation is saturated.

def rotate(x, t, n):
    return ((x << t) & ((1 << n)-1)) | (x >> (n-t))

def base_shapes(q):
    units = [u for u in range(1,q) if gcd(u,q)==1]
    for b in range(1,q):
        if q%b:
            continue
        # First full fiber 0, second b, normalized by a quotient unit.
        stabilizer = [(u, t) for u in units for t in (0,b)
                      if {t,(u*b+t)%q} == {0,b}]
        rem = [x for x in range(1,q) if x != b]
        for c in rem:
            for d,e in combinations((x for x in rem if x != c),2):
                if gcd(q,b,c,d,e)!=1:
                    continue
                if any(((u*c+t)%q, *sorted(((u*d+t)%q,(u*e+t)%q)))
                       < (c,d,e) for u,t in stabilizer):
                    continue
                yield b,c,d,e

def sweep(q):
    n = 3*q
    stats = Counter()
    survivors = []
    top = 0
    for b,c,d,e in base_shapes(q):
        stats["quotient"] += 1
        fiber = {0:3, b:3, c:2, d:1, e:1}
        cap = Counter()
        for x,i in fiber.items():
            for y,j in fiber.items():
                if x!=y:
                    cap[(x-y)%q] += min(i,j)
        if max(cap.values()) < 6:
            continue
        stats["possible"] += 1
        fixed = [0,q,2*q,b,b+q,b+2*q,c,c+q]
        for v,w in product(range(3), repeat=2):
            D = fixed + [d+v*q,e+w*q]
            block = sum(1<<x for x in D)
            half = [(block & rotate(block,t,n)).bit_count()
                    for t in range(1,n//2+1)]
            assert sum(half)==45 and half[q-1]==7
            if max(half[:q-1]+half[q:]) < 6:
                continue
            stats["overlap"] += 1
            rmax = max(half)
            # P({x})=x-D. Intersect these masks for the 1024 holes
            # in D. By translation, each anchor block has exactly
            # the same multiplicity histogram.
            neg = sum(1<<((-x)%n) for x in D)
            masks = [(1<<n)-1]
            for x in D:
                p = rotate(neg,x,n)
                masks += [a&p for a in masks]
            freq = Counter(a.bit_count() for a in masks)
            assert freq[0]==0 and sum(freq.values())==1024
            eligible = 1024-freq[1]
            ks = []
            for k in range(2,rmax+1):
                # The k anchor blocks all contain the anchor hole
                # (size >=2 since k<10) and its four pair-subsets.
                # Downward closure allows all four to be deducted
                # from the repeated counts.
                bound = k*eligible - 4*(k-1)
                if bound >= 1025:
                    ks.append(k)
                top = max(top,bound)
                eligible -= freq[k]
            if ks:
                survivors.append((b,c,d,e,v,w,tuple(ks)))
    return stats,survivors,top

remaining = {}
for q in range(5,28,2):
    stats,remaining[q],top = sweep(q)
    print("q",q,"quotient/possible shapes, overlap-qualified lifts,",
          "surviving lifts, largest local bound:",
          *(stats[k] for k in ("quotient","possible","overlap")),
          len(remaining[q]),top,flush=True)
    if 0 < len(remaining[q]) <= 4:
        print("survivors:",remaining[q],flush=True)
print("total lifts needing a placement-mask test:",
      sum(map(len,remaining.values())))
```
