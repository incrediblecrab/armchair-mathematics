```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np

# A^2+2A=2J+3I gives an entrywise, rather than spectral,
# obstruction to small rectangle loads. It uses only open neighborhoods.
V = range(16)
S = {1, 2, 4, 8, 15}
A = np.array([[int((x ^ y) in S) for y in V] for x in V], dtype=int)
I = np.eye(16, dtype=int)
assert np.all((A + 2*I) @ A == 2 + 3*I)
N = [sum(1 << x for x in V if A[i,x]) for i in V]
upper = [2,4,6,8,8,10,12,13,15,16,18,19,22,23,24,25]
for b in range(1,17):
    # For any incidence matrix H of degree b, D=A H A' is a matrix
    # of independent rectangle loads. If D <= kJ, then multiplying by
    # A'+2I gives 10b J + 3 A H <= 7k J. Each column of H is a b-set.
    gs = Counter(max((t & n).bit_count() for n in N)
                 for C in combinations(V,b) for t in [sum(1<<x for x in C)])
    g = min(gs)
    lo = max((10*b+3*g+6)//7, (25*b+15)//16)
    assert lo <= upper[b-1]
    print(b, "min peak neighborhood on a fiber", g, "all-host interval", (lo,upper[b-1]))

# In the two potentially unresolved cases, characterize the local thickness
# vectors u(y)=e_B(N(x),{y}). Enumerate instead the nonnegative slacks
# k*1-Au: they have sum 16k-25b (or use A*u-h*1 for a complement host).
# Test integer u, legitimate coordinate bounds and ALL maximal independent
# sets, not just neighborhoods. Use only the small-slack cases here.
for b,k in [(3,5),(7,11),(14,22)]:
    total = 16*k-25*b
    def compositions(total, size, prefix=()):
        if size == 1:
            yield prefix+(total,)
        else:
            for j in range(total+1):
                yield from compositions(total-j,size-1,prefix+(j,))
    patterns = Counter()
    for t in compositions(total,16):
        # 3u = (7k-10b)1 - (A+2I)t.
        h = (7*k-10*b) - (A+2*I) @ t
        if np.any(h%3) or min(h)<3*max(0,b-11) or max(h)>3*min(5,b):
            continue
        u = h//3
        assert sum(u) == 5*b and np.all(A@u == k-np.array(t))
        patterns[tuple(sorted(Counter(u).items()))] += 1
    print("b,k", b,k, "all local neighborhood-load histograms", dict(patterns))
```
