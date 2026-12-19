```python
from itertools import combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np

M = 4096
I = np.arange(M)
E = [4**i for i in range(6)]
c = sum(E)
def add(x,y):
    return x ^ y ^ ((x & y & 0x555) << 1)
def neg(x):
    return x ^ ((x & 0x555) << 1)
def coords(x):
    return tuple((int(x) >> (2*i)) & 3 for i in range(6))
def dp(terms, cap):
    a = np.zeros((cap+1, M), dtype=np.int64)
    a[0,0] = 1
    for v in terms:
        a[1:] += a[:-1][:,add(I,neg(v))]
    assert all(int(r.sum()) == comb(len(terms),j) for j,r in enumerate(a))
    return a
def seed(reps):
    return [v for g,m in zip(reps,(3,3,3,3,2,2))
            for v in (g,c-g) for _ in range(m)]

# All kernels of order <16 already die with six additions by the zero-28
# test except K={0,682}; the invertible case was exhausted separately.
# For the exceptional image H, the quotient is C2. If six addition residues
# are mixed, their triples hit both quotient classes. If all are nonzero,
# triples and quadruples hit both. Full projected seed layers 11 and 12
# therefore leave no 24-hole in either case. It remains to test all-in-H.
a = dp(seed([0]+E[:5]),32)
k = 682
def rep(x):
    return np.minimum(x, add(x,k))
def hsum(x,y):
    return int(rep(add(x,y)))
def hneg(x):
    return int(rep(neg(x)))
h = []
for r in a:
    missing = (r == 0) & (r[add(I,k)] == 0)
    h.append(set(map(int,rep(I[missing]))))
print("K=682 projected hole counts, k=4..13:", [len(h[j]) for j in range(4,14)])
assert not h[11] and not h[12]

# If all six terms are in H and avoid zero-28, their sum s is missing in
# layer 10 and deleting any single term gives a hole in layer 9.
tried = survivors = 0
example = None
for s in sorted(h[10]):
    options = sorted(h[5] & {hsum(s,hneg(y)) for y in h[9]})
    for U in combinations_with_replacement(options,6):
        total = 0
        for x in U:
            total = hsum(total,x)
        if total != s:
            continue
        tried += 1
        sums = [{0}]
        for x in U:
            shifted = [{hsum(y,x) for y in row} for row in sums]
            if any(not row <= h[5+j] for j,row in enumerate(shifted)):
                break
            sums = [sums[0]] + [sums[j] | shifted[j-1] for j in range(1,len(sums))] + [shifted[-1]]
        else:
            survivors += 1
            if example is None:
                example = U
print("K=682 all-in-image, six additions: candidates with correct total, survivors, first:",
      tried,survivors,example)

# All 255 order-16 kernels have full projected layers 5..21. Their
# quotient Q=C4^2 has D(Q)=7. With six additions either a nonempty
# subsequence has quotient sum 0, forcing a zero 28, or all quotient
# targets are subset sums (append the negative target and use D(Q)).
# Projected layers 8..14 are full, so the latter gives every 24-target.
# Exhibit five additions and a missing target for a realizable order-16 kernel.
S = seed([0,E[0],E[1],E[2],E[0]+E[1],E[0]+E[2]])
U = [E[3]]*3 + [E[4]]*2
t = 3*E[4]
b = dp(S+U,28)
print("order-16 explicit inner length 37: N28, t, N24(t), #holes, total N24:",
      int(b[28,0]),coords(t),int(b[24,t]),np.count_nonzero(b[24]==0),int(b[24].sum()))
assert b[28,0] == b[24,t] == 0
nonzero28 = full24 = bothfail = 0
minimum = None
for x in range(M):
    n = int(b[28,0]+b[27,neg(x)])
    layer = b[24]+b[23,add(I,neg(x))]
    y = int(layer.argmin())
    v = int(layer[y])
    nonzero28 += n>0
    full24 += v>0
    bothfail += n==v==0
    trial = (n+v,n,v,x,y)
    if minimum is None or trial < minimum:
        minimum = trial
print("all 4096 next terms: positive N28, full24, joint survivors:",nonzero28,full24,bothfail)
print("min next-step full coefficient (total,N28,minN24,x,t):",minimum)

# Recover explicit minimizing targets for the frame control and the
# reported extremizing perturbed frame (mask 2, D=(0,1,2,3)).
large = [0]+E[:5]
for label, moved in [("control",False),("perturbed minimum",True)]:
    frame = [v for v in large+[E[5]] for _ in range(3)]
    for i,g in enumerate(large):
        frame.extend([add(g,2*E[(i+d)%6]) for d in range(4)] if moved and i==1 else [g]*4)
    f = dp(frame,28)
    low = int(f[24].min())
    minimizers = np.flatnonzero(f[24]==low)
    print(label, "N28, minN24, #minimizers, explicit t, full coefficient:",
          int(f[28,0]),low,len(minimizers),coords(minimizers[0]),int(f[28,0])+low)
```
