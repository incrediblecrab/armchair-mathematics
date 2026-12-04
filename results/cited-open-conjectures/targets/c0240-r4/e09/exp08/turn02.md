```python
import numpy as np
from collections import Counter
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def subs(mask):
    a = [mask]
    while a[-1]:
        a.append((a[-1] - 1) & mask)
    return np.array(a[::-1], dtype=np.int32)

def key(x):
    a = x & 127
    return x ^ (a << 7) ^ (a << 14)

A = (1 << 21) - 1
points = [(i,j) for i in (2,4) for j in range(3)] + [(5,0),(5,1),(6,0)]
shifts = [sum(1 << ((i+s)%7 + 7*((j+t)%3)) for i,j in points)
          for s in range(7) for t in range(3)]
B = shifts[0]
good = np.zeros(1 << 21, dtype=bool)
for b in shifts:
    good[key(subs(A ^ b))] = True
P = key(subs(A ^ B))
R = subs(B)
lookup = key(R)[:,None] ^ P
assert good.sum() == 62322 and lookup.shape == (512,4096)
templates = [("ball", [0] + [1 << i for i in range(7)])]
for s in range(7):
    fixed = sum(1 << ((i+s)%7) for i in (2,4,5,6))
    templates.append((f"cube{s}", subs(127 ^ fixed)))

sizes = np.array([m.bit_count() for m in range(256)])
M = np.arange(256)
rowcodes = (np.arange(512, dtype=np.int32) << 8)[:,None]
for name,L in templates:
    # Each entry records exactly which of the eight words work against
    # that individual principal word, at that center restriction.
    flags = np.zeros(lookup.shape, dtype=np.uint8)
    overlap = np.zeros(512, dtype=np.int32)
    for j,a in enumerate(L):
        flags |= good[lookup ^ int(a)].astype(np.uint8) << j
        overlap |= (R == (key(int(a)) & B)).astype(np.int32) << j
    kept = np.bincount((rowcodes + flags).ravel(), minlength=512*256).reshape(512,256)
    for j in range(8):
        v = kept.reshape(512,-1,2,1 << j)
        v[:,:,0,:] += v[:,:,1,:]
    disjoint = (overlap[:,None] & M) == 0
    best = [int(np.where(disjoint[:,sizes == k], kept[:,sizes == k] + k, -1).max())
            for k in range(1,9)]
    # Center restriction times principal displacement ranges over all
    # 2^21 words exactly once, so this also bounds unrestricted extensions.
    pool = kept.sum(axis=0)
    print(name, "best disjoint single-subpacket trade for sizes 1..8:", best,
          "unrestricted common pool for full packet:", int(pool[255]),
          "subtemplates with pool >=4097 by size:",
          [int(((pool >= 4097) & (sizes == k)).sum()) for k in range(1,9)])

# Simultaneously allow arbitrary individual words from two principal
# families. This optimizes all punctured cube packets in those fibers,
# without choosing a packet order or requiring entire packets to move.
certs = Counter()
for b in shifts[1:]:
    c = A ^ (B | b)
    left = subs(b & ~B)[1:]
    right = subs(B & ~b)[1:]
    assert len(left) == len(right)
    # Quotient by the common free coordinates c. Two exclusive cosets
    # have any conflict iff they have one at maximum difference on c:
    # hitting every B+t is monotone in the raw difference support.
    bad = ~good[key(left[:,None] | right | c)]
    matching = maximum_bipartite_matching(csr_matrix(bad), perm_type="column")
    rows = np.flatnonzero(matching >= 0)
    cols = matching[rows]
    assert len(set(map(int,cols))) == len(rows) and bad[rows,cols].all()
    # Lift each matched edge u,v to x=u|z, y=v|(c^z) for every z⊆c.
    # All have exactly the indicated bad difference. A minimum quotient
    # vertex cover also lifts, so the resulting matching number is exact.
    delta = left[rows] | right[cols] | c
    assert all(np.all(delta & h) for h in shifts)
    common_size = 1 << c.bit_count()
    optimum = 8192 - common_size - common_size*len(rows)
    certs[(common_size, len(left), len(rows), optimum)] += 1
print("two-principal arbitrary-word optima:",
      "{(shared words, exclusive cosets per side, matching size, optimum): shifts}")
print(dict(sorted(certs.items())))
```
