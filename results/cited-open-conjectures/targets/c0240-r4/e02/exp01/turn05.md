```python
from collections import Counter
from itertools import combinations
from math import isqrt

# Extend the same six-witness test to arbitrarily large prime moduli.
# Write s=min(|B|,p-|B|). Complementing B does not change any defect.
# A defect-one direction makes B an affine interval, already settled.
# If some direction has defect two, rescale it to 1. The smaller side
# then consists of exactly two runs [0,a) and u+[0,b), with a+b=s.
def directions(A, p=None):
    counts = Counter()
    for x, y in combinations(A, 2):
        d = abs(y-x)
        if p is not None:
            d = min(d, p-d)
        counts[d] += 1
    s = len(A)
    if s-1 in counts.values():
        return None
    return sum(c == s-2 for c in counts.values())

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

for s in range(4, 17):
    cutoff = 12*(s-1)
    finite, symbolic = Counter(), Counter()
    exceptional = None
    for a in range(1, s//2+1):
        b = s-a
        for p in range(2*s+1, cutoff+1):
            if not prime(p):
                continue
            for u in range(a+1, p-b):
                A = (*range(a), *range(u,u+b))
                h = directions(A,p)
                finite[h] += 1
                if h is not None and h > 2:
                    exceptional = ("finite",p,A,h)
                    break
            if exceptional:
                break
        if exceptional:
            break

        # A directed difference has form e*u+c, |e|<=1, |c|<=s-1.
        # If two distinct forms coincide, then 2*u=v mod p for some
        # |v|<=4(s-1). For such v, doubled coordinates are ordinary
        # integers 2*i or v+2*j. Two directed differences of doubled
        # coordinates differ by at most 12(s-1)<p, so integer equality
        # is exact, including comparisons to the negative difference.
        # Outside these v no distinct forms coincide; one separated
        # integer configuration gives this entire generic case.
        vs = [*range(-4*(s-1),4*(s-1)+1), 8*s+1]
        for v in vs:
            A = (*range(0,2*a,2), *range(v,v+2*b,2))
            if len(set(A)) != s:
                continue
            h = directions(A)
            symbolic[h] += 1
            if h is not None and h > 2:
                exceptional = ("symbolic",a,b,v,A,h)
                break
        if exceptional:
            break
    if exceptional:
        print("OBSTRUCTION TO SIEVE",s,exceptional,flush=True)
        continue
    fm = max((x for x in finite if x is not None),default=0)
    sm = max((x for x in symbolic if x is not None),default=0)
    print("s",s,"finite cutoff",cutoff,"two-run parameter checks",
          (sum(finite.values()),sum(symbolic.values())),
          "maximum folded defect-two directions outside affine intervals",
          (fm,sm),flush=True)

# For p>=11 one direction has at most five pairs of T, since it is a
# p-cycle. Five forces T to be a six-run in that direction. Every other
# direction then has at most four pairs: check p=11 and the wrap-free
# difference pattern for p>=13. Thus two directions cover at most nine.
for p in (11,13):
    A = range(6)
    counts = Counter(min(y-x,p-(y-x)) for x,y in combinations(A,2))
    print("six-run folded pair multiplicities",p,sorted(counts.values(),reverse=True))

# Independent certificate for an equality case in the requested range.
p = 18
H = {0,3,6,9,12,15}
B = H | {1}
T = (0,1,3,6,9,12)
E = {1,4,7,10,13}
def mask(A):
    return sum(1 << x for x in A)
blocks = [mask({(x+t)%p for x in B}) for t in T]
hm, em = mask(H), mask(E)
# Choose exactly the ten triples avoiding label 1 (the shift t=1).
picks = [j for j in range(64) if j.bit_count()==3 and not (j & 2)]
accept = set(picks) | {j for j in range(64) if j.bit_count()>=4}
w = [0]*64
for S in range(1 << p):
    j = sum(1 << i for i,r in enumerate(blocks) if S & r == r)
    w[j] += 1
    assert (j in accept) == ((S & hm)==hm and (S & em).bit_count()>=3)
assert all(j & k for j in accept for k in accept)
assert all(w[j]>=w[63^j] for j in picks)
print("n=18 equality certificate: B,T",sorted(B),T,"triples",picks,
      "nonzero accepted (mask,weight)",[(j,w[j]) for j in sorted(accept) if w[j]],
      "total",sum(w[j] for j in accept),"benchmark",1 << (p-len(B)))
```
