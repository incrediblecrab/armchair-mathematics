```python
from itertools import product
from collections import Counter
import numpy as np

# Encode (x,y) in C_3^2 as x+3*y. A site has two indexed copies
# of (u at this block, v[u] at the next), for u=+e1,-e1,+e2,-e2.
H = range(9)
U = (1, 2, 3, 6)
def hsum(m, v):
    return sum(a*(b%3) for a,b in zip(m,v))%3 + 3*(sum(a*(b//3) for a,b in zip(m,v))%3)

choices = [[] for _ in H]
for m in product(range(3), repeat=4):
    incoming = hsum(tuple(-a for a in m), U)
    choices[incoming].append(m)
M = np.array(choices, dtype=np.int16)
assert M.shape == (9,9,4)
L = M.sum(axis=2).astype(np.uint64)
twists = np.array(list(product(H, repeat=4)), dtype=np.int16)
plusmark = np.array([(s%3+1)%3+3*(s//3) for s in H])
classes, pumped = Counter(), Counter()
exception = []
for off in range(0,len(twists),96):
    v = twists[off:off+96]
    out = (np.einsum('ijc,bc->bij', M, v%3)%3 +
           3*(np.einsum('ijc,bc->bij', M, v//3)%3))
    batch = np.arange(len(v))[:,None]
    D = np.broadcast_to(np.eye(9,dtype=np.uint64),(len(v),9,9)).copy()
    for h in range(1,10):
        E = np.zeros_like(D)
        for j in range(9):
            E |= D[batch,out[:,:,j],:] << L[None,:,j,None]
        D = E
        if h == 5:
            # D[:,s,t] bit l: from incoming s to final carry t, length l.
            # With the mark, closure is from s+e1 to s, at ordinary length 20.
            un = ((D[:,H,H] >> 21)&1).astype(bool)
            ma = ((D[:,plusmark,H] >> 20)&1).astype(bool)
    pump = ((D[:,H,H] >> 36)&1).astype(bool)
    for i,w in enumerate(v):
        classes[bool(un[i].any()),bool(ma[i].any())] += 1
        pu,pm = (un[i]&pump[i]).any(), (ma[i]&pump[i]).any()
        pumped[bool(pu),bool(pm)] += 1
        if not (pu or pm):
            exception.append(tuple(map(int,w)))
print("h=5 (unmarked,marked) existence:",dict(classes))
print("same carry also admits 9 more sites of length 36:",dict(pumped))
print("no progression certificate:",len(exception),exception[:20])

# Independent indexed count for the untwisted sequence at h=5:
# the marked coordinate has polynomial 2z+z^2+2z^3; the other nine
# coordinates each have 1+4z^2+z^4.
p = [1]
for _ in range(9):
    q = [0]*(len(p)+4)
    for i,a in enumerate(p):
        for j,b in ((0,1),(2,4),(4,1)):
            q[i+j] += a*b
    p = q
print("untwisted h=5 indexed counts, without/with mark:",0,2*p[19]+p[18]+2*p[17])
```
