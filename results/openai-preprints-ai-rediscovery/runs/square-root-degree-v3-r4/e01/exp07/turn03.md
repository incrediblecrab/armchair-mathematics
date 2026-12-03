```python
import numpy as np
from itertools import combinations
from collections import Counter

# A new global charge maximum requires every singleton to be positive:
# a nonpositive coordinate gives a free query. Find every all-positive
# six-bit cubic, then try extending it by a minimal-influence coordinate.
def groups(a):
    _, ids = np.unique(a, axis=0, return_inverse=True)
    ids = ids.ravel()
    p = ids.argsort()
    return np.split(p, np.flatnonzero(np.diff(ids[p])) + 1)

x = np.arange(16, dtype=np.int32)
t = np.arange(65536, dtype=np.int32)
H = np.array([[(-1)**((u&s).bit_count()) for s in range(16)] for u in range(16)],
             dtype=np.int32)
W = (((t[:,None] >> x) & 1) @ H).astype(np.int16)
cub = [s for s in range(16) if s.bit_count()==3]
quad = [s for s in range(16) if s.bit_count()==2]
lin = [1,2,4,8]
v = t[W[:,15]==0]
parts = []
for g in groups(W[v][:,cub]):
    w = v[g]
    a,b = np.repeat(w,len(w)),np.tile(w,len(w))
    parts.append((a,b))
A,B = (np.concatenate(z) for z in zip(*parts))
T = A.astype(np.int64) | (B.astype(np.int64)<<16)
sig = np.column_stack((W[A][:,cub], W[A][:,quad]-W[B][:,quad])).astype(np.int8)
li = np.column_stack((W[A][:,lin]+W[B][:,lin], W[A,0]-W[B,0]))
pop = W[A,0]+W[B,0]
six = []
for g in groups(sig):
    for start in range(0,len(g),64):
        h = g[start:start+64]
        ok = pop[h,None] > pop[g]
        for j in range(5):
            ok &= (li[h,j,None]+li[g,j]>0)
        i,j = np.nonzero(ok)
        six.extend(int(T[a]) | (int(T[b])<<32) for a,b in zip(h[i],g[j]))
print("six-bit cubics with every singleton positive:", len(six))
print("mean numerator /64:", Counter(2*t.bit_count()-64 for t in six))

# For n=7, write c_S=4*fhat(S), all integral. Set A_k=sum_{|S|=k} c_S^2.
# 3*A0+2*A1+A2 + 4*sum |c_i| <= 48 by Parseval and Inf_i >= |fhat(i)|.
# All c_i=1, since increasing one to 2 costs 10 above baseline 6*n.
# delta_i=sum_{S containing i} c_S^2 - 4 is nonnegative and even
# (the signed sum of incident coefficients is divisible by 4, by flipping i
# at the all-plus input). sum delta_i=6-3*A0-A2. At least 4+A2/2 indices
# have delta_i=0, more than A2 since A2<=6. At such an index the derivative
# is (1 + three signed characters)/4 and is {0,1}-valued. The product of
# the three signed characters is identically 1. Thus either two are linear
# and one quadratic, or they are the three pairs on a triangle. At most A2
# indices can be of the first type (two quadratic Fourier incidences each).
# Hence some derivative is a triangle indicator, and restricting its index
# to + preserves every other singleton. Conversely extend the plus slice
# g on such a triangle fiber E by setting the minus slice to g-2*1_E.
def extensions(tabs,n):
    fibers = []
    for I in combinations(range(n),3):
        for r in range(4):
            E = sum(1<<x for x in range(1<<n)
                    if sum(((x>>i)&1)<<k for k,i in enumerate(I)) in (r,7-r))
            fibers.append(E)
    return [t | ((t ^ E) << (1<<n)) for t in tabs for E in fibers if t&E == E]

seven = extensions(six,6)
print("seven-bit extensions (last coordinate thin triangle):", len(seven))
if seven:
    print("first witness",hex(seven[0]),"mean numerator /128:",
          Counter(2*t.bit_count()-128 for t in seven))
    # For 8 all indices are thin triangles. To avoid dependence on which
    # index was last in the 7-bit list, also permute its distinguished index.
    def swap(t,n,i,j):
        return sum(((t>>x)&1) << (x ^ (((x>>i ^ x>>j)&1)*((1<<i)^(1<<j))))
                   for x in range(1<<n))
    sev_all = {swap(t,7,6,i) for t in seven for i in range(7)}
    print("seven, distinguished-index symmetry removed:",len(sev_all))
    eight = extensions(sev_all,7)
    print("eight-bit all-positive:", len(eight))
    if eight:
        print("first witness",hex(eight[0]))
```
