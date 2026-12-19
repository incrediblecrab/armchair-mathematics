```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
import numpy as np

def pairings(I):
    if not I:
        yield ()
    else:
        for j in range(1, len(I)):
            for rest in pairings(I[1:j] + I[j+1:]):
                yield ((I[0], I[j]),) + rest

@cache
def masks(H):
    good, bad = defaultdict(int), defaultdict(int)
    p = [3**i for i in range(H)]
    j = 0
    for six in combinations(range(H), 6):
        for edges in pairings(six):
            bit = 1 << j
            j += 1
            for z in product(range(3), repeat=3):
                good[sum(t*p[a] + (2-t)*p[b] for t,(a,b) in zip(z,edges))] |= bit
                if any(z):
                    bad[sum(t*p[a] + (-t%3)*p[b] for t,(a,b) in zip(z,edges))] |= bit
    return good, bad

def prior_misses(H,h):
    b,s = h+1,H-h-1
    rows = list(product(range(3), repeat=s))
    index = {x:i for i,x in enumerate(rows)}
    good,bad = masks(H)
    p = [3**i for i in range(H)]
    dots = [[-sum(a*c for a,c in zip(x,z))%3 for x in rows] for z in rows[1:]]
    tails = [sum(t*q for t,q in zip(z,p[b:])) for z in rows[1:]]
    for prefix in combinations_with_replacement(range(len(rows)),b-1):
        last = tuple((1-sum(rows[i][k] for i in prefix))%3 for k in range(s))
        if index[last] < prefix[-1]:
            continue
        I = prefix+(index[last],)
        yes = no = 0
        for tail,d in zip(tails,dots):
            v = tail + sum(d[i]*q for i,q in zip(I,p))
            yes |= good.get(v,0)
            no |= bad.get(v,0)
        if not yes & ~no:
            Y = np.array([rows[i] for i in I], dtype=int)
            X = np.column_stack((np.eye(b,dtype=int),Y))[1:].T
            yield X, factorial(b)//prod(factorial(n) for n in Counter(I).values())

@cache
def subspaces(h):
    # All linear 3-spaces, represented by the codes of their 27 points.
    Z = np.array(list(product(range(3),repeat=3)))
    p = 3**np.arange(h)
    out = []
    for piv in combinations(range(h),3):
        slots = [(i,j) for i in range(3) for j in range(piv[i]+1,h) if j not in piv]
        for x in product(range(3), repeat=len(slots)):
            B = np.zeros((3,h),dtype=int)
            B[range(3),piv] = 1
            for ij,val in zip(slots,x):
                B[ij] = val
            out.append((Z@B%3)@p)
    assert len(out) == {4:40,5:1210}[h]
    return np.array(out)

@cache
def caps(H):
    C = np.array(list(product(range(3),repeat=H)),dtype=np.int16)
    return C,C.sum(axis=1)

def classify(X):
    H,h = X.shape
    C,L = caps(H)
    code = (C@X%3)@(3**np.arange(h))
    # If some heavy-only layer is full in rank five, add fixed packets
    # to reach ten selected out of twenty. At least 20-2H packets are
    # available beyond the heavies. This works for every light placement.
    if h == 5:
        for k in range(2*H-10,11):
            if np.unique(code[L==k]).size == 243:
                return "full layer + padding"

    # Generalize the centered matching certificate: use any 12 heavy
    # packets, not necessarily both packets at six distinct labels.
    # Their six-sums need only CONTAIN a linear 3-space. Then the
    # remaining 49 terms give exactly 27 summing into its triple image.
    six,S = C[L==6],code[L==6]
    zero = six[S==0]
    if not len(zero):
        return "no six-packet zero"
    planes = subspaces(h)
    avail = np.zeros(3**h,dtype=bool)
    for reserve in C[L==12]:
        if not np.any(np.all(zero<=reserve,axis=1)):
            continue
        avail.fill(False)
        avail[S[np.all(six<=reserve,axis=1)]] = True
        if np.any(np.all(avail[planes],axis=1)):
            return "12-packet reserve"
    return "six-packet zero only"

for H,h,expected in [(7,4,110),(7,5,87),(8,5,1773),(9,5,15840)]:
    counts,reps,first = Counter(),Counter(),{}
    for X,n in prior_misses(H,h):
        why = classify(X)
        counts[why] += n
        reps[why] += 1
        first.setdefault(why,X[h+1:].tolist())
    assert sum(counts.values()) == expected
    print((H,h), "ordered fixed-basis templates:",dict(counts),
          "basis-permutation orbits:",dict(reps),
          "first residual tails after 0,e1,...,eh:",
          {k:v for k,v in first.items() if k in ("no six-packet zero","six-packet zero only")})
```
