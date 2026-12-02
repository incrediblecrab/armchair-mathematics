```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import shutil
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

for root in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path("/opt/homebrew/share/gap/pkg"), Path("/usr/share/sagemath")):
    if root.is_dir():
        print("table resources:", [str(p) for pat in ("*[cC][tT][bB][lL]*", "ctoa*.tbl*", "*[aA]tlas[rR]ep*")
                                   for p in root.glob(pat)])
print("C++ compiler:", shutil.which("c++"))

def perm(*cycles):
    p = list(range(24))
    for cyc in cycles:
        for i,j in zip(cyc, cyc[1:]+cyc[:1]):
            p[i-1] = j-1
    return Permutation(p)
a = perm(tuple(range(1,24)))
b = perm((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16))
M = PermutationGroup([a,b])
print("generator orders and group order:", a.order(), b.order(), M.order())
assert M.order() == 10200960

# The two reciprocal cyclic Golay codes are distinguished by b.
for powers in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    poly = sum(1<<j for j in powers)
    code = [0]
    for j in range(12):
        row = (poly<<j) | (1<<23)
        code += [c^row for c in code]
    S = set(code)
    if all(sum(1<<b(i) for i in range(24) if (c>>i)&1) in S for c in code):
        break
else:
    raise ValueError("Neither cyclic Golay code is invariant")
print("Golay polynomial exponents:", powers, "weights:", sorted(Counter(c.bit_count() for c in code).items()))
C = np.array([[(c>>i)&1 for i in range(24)] for c in code],dtype=np.int16)
signs = 1-2*C

# Coordinates are scaled by sqrt(8). The distinguished coordinates are
# 23 and 0, so M23 fixes 23 and M22 fixes both (zero-based).
v = np.ones(24,dtype=np.int16); v[23]=5
v1 = np.ones(24,dtype=np.int16); v1[0]=5
x = np.ones(24,dtype=np.int16); x[0]=-3
w0 = np.ones(24,dtype=np.int16); w0[23]=-3

def short_vectors():
    for i,j in combinations(range(24),2):
        X=np.zeros((4,24),dtype=np.int16)
        X[:,i]=[4,4,-4,-4]; X[:,j]=[4,-4,4,-4]
        yield X
    even_signs=np.array([[1-2*((s>>i)&1) for i in range(8)] for s in range(256)
                         if not s.bit_count()%2],dtype=np.int16)
    for mask in C[C.sum(axis=1)==8]:
        X=np.zeros((128,24),dtype=np.int16)
        X[:,mask.astype(bool)]=2*even_signs
        yield X
    for i in range(24):
        y=np.ones(24,dtype=np.int16); y[i]=-3
        yield signs*y

degrees=Counter()
for W in short_vectors():
    assert np.all((W*W).sum(axis=1)==32)
    degrees["all norm 4"]+=len(W)
    U=W[W@v==8]
    degrees["Co3, v.w=1"]+=len(U)
    degrees["HS, also v1.w=3"]+=int(np.sum(U@v1==24))
    degrees["McL, also x.w=2"]+=int(np.sum(U@x==16))
print("cardinalities:",dict(degrees))
print("known coset indices:", {"Co3":495766656000//M.order(),
      "HS":44352000//443520,"McL":898128000//443520})
print("distinguished vector products:", [int(w0@t)//8 for t in (v,v1,x)])
```
