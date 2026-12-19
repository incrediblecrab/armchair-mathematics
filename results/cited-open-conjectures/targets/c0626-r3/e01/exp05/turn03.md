```python
from itertools import product, permutations
from collections import defaultdict
import numpy as np
from time import monotonic

# q=9: send v to w=2v-1 in C9^4. A 36-selection has original sum
# zero iff its signed sum is zero. Opposite vertices now cancel.
# Write the profile as P opposite pairs plus u_i unmatched copies at
# the dominant vertex of each of the 8 pairs. If P>=18 we are done.
# Otherwise, 4<=P<=17, sum(u)=68-2P, 0<=u_i<=8. It suffices to find
# x<=u of even length t in [36-2P,36] with signed sum zero. This test
# is independent of the distribution of the P pairs.
q = 9
m = 36
V = [tuple((i >> b) & 1 for b in (3,2,1,0)) for i in range(16)]
def orientation(o):
    return tuple((15-i if (o>>i)&1 else i) for i in range(8))

def orbit(o):
    D = set()
    for perm in permutations(range(4)):
        base = [sum(V[v][perm[b]]<<(3-b) for b in range(4)) for v in orientation(o)]
        for f in range(16):
            img = [v^f for v in base]
            D.add(sum(1<<(15-v) for v in img if v>=8))
    return D

orbits = {}
todo = set(range(256))
while todo:
    o = min(todo)
    O = orbit(o)
    orbits[o] = len(O)
    todo -= O
print("signed orientation representatives and orbit sizes:", orbits, flush=True)

T = np.array(list(product(range(9),repeat=4)),dtype=np.int16)
powers = np.array([729,81,9,1], dtype=np.int32)
tail = np.zeros((9,)*6,dtype=np.uint8)
for ax in range(6):
    shape = [1]*6
    shape[ax]=9
    tail += np.arange(9,dtype=np.uint8).reshape(shape)

# Each orthant rooted at x represents all unmatched cores containing
# this particular selection. Label it by the number of pairs it needs.
def exact_core_table(o):
    W = 2*np.array([V[v] for v in orientation(o)],dtype=np.int16)-1
    left = ((T@W[:4])%9)@powers
    right = ((-T@W[4:])%9)@powers
    buckets = defaultdict(list)
    for i,k in enumerate(left.tolist()):
        buckets[k].append(i)
    indexes = [(i,j) for j,k in enumerate(right.tolist()) for i in buckets.get(k,())]
    assert len(indexes)==6561
    a,b=np.array(indexes).T
    X = np.column_stack((T[a],T[b]))
    sz = X.sum(axis=1)
    keep=(sz<=36)&(sz%2==0)
    X,sz=X[keep],sz[keep]
    Q = np.full((9,)*8,19,dtype=np.uint8)
    Q[tuple(X.T)] = (36-sz)//2
    for ax in range(8):
        np.minimum.accumulate(Q,axis=ax,out=Q)
    return Q,len(sz)

# Count oriented cores, not full profiles: a tied pair may admit two
# orientations. Duplicates do not affect a universal coverage test.
hist=np.zeros(69,dtype=np.int64)
bad=np.zeros_like(hist)
start=monotonic()
for o,weight in orbits.items():
    Q,ncuts=exact_core_table(o)
    h=np.zeros_like(hist)
    b=np.zeros_like(hist)
    sample=None
    for i,j in product(range(9),repeat=2):
        s=tail+(i+j)
        ok=(s>=34)&(s<=60)&(s%2==0)
        fail=ok & (2*Q[i,j]+s>68)
        h+=np.bincount(s[ok],minlength=69)
        b+=np.bincount(s[fail],minlength=69)
        if sample is None and np.any(fail):
            t=np.unravel_index(fail.argmax(),fail.shape)
            u=(i,j)+tuple(map(int,t))
            sample=(u,(68-sum(u))//2)
    hist+=weight*h
    bad+=weight*b
    print("orientation, cuts, residual cores, first (u,P):",
          o,ncuts,int(sum(b)),sample,flush=True)
    del Q
print("P, oriented cores, not covered using intact pairs only:")
for p in range(4,18):
    s=68-2*p
    print(p,int(hist[s]),int(bad[s]))
print("seconds:",round(monotonic()-start,1))
```
