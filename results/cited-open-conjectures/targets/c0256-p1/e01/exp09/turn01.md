```python
from itertools import product
from collections import Counter
import numpy as np

I = ((0,1), (0,2), (1,2), (0,1,2))
def sums(t):
    return tuple(sum(t[i] for i in J) for J in I)

low = Counter(tuple(v//8 for v in sums(r)) for r in product(range(8), repeat=3))
carries = list(product(range(2), range(2), range(2), range(3)))
ci = {c:i for i,c in enumerate(carries)}
digits = np.array(list(product(range(4), repeat=4)), dtype=int)
bitsums = [np.array(sums(b)) for b in product(range(2), repeat=3)]
S = 256*len(carries)
def transition(sign):
    T = np.empty((S,8), dtype=np.int32)
    for j,c in enumerate(carries):
        for b,q in enumerate(bitsums):
            v = q + c
            cn = ci[tuple(v//2)]
            dn = (digits + sign*(q - v%2)) % 4
            T[256*j:256*j+256,b] = 256*cn + dn @ [64,16,4,1]
    return T
T = [transition(1), transition(-1)]
print("initial low-carry patterns, multiplicities:", sorted(low.items()), flush=True)

# F(u) = sum_j (-1)^j bit_j(u) mod 4, least significant bit first.
# Count paths ending with the original low carry and each of 256 defects.
# Complete diagonal coverage lets the four sums' high two bits be chosen
# independently while the lower six cell bits add exactly as in Z/64.
W = {}
for c in low:
    w = np.zeros(S, dtype=np.uint64)
    w[256*ci[c]] = 1
    W[c] = w
for k in range(1,17):
    diag = []
    mins = []
    reach = []
    for c,w in W.items():
        a = np.flatnonzero(w)
        n = np.zeros_like(w)
        np.add.at(n, T[(k-1)%2][a].ravel(), np.repeat(w[a],8))
        assert int(n.sum()) == 8**k
        if k == 2:
            brute = np.zeros_like(w)
            F = (0,1,-1,0)
            for u in product(range(4), repeat=3):
                v = tuple(s+t for s,t in zip(sums(u),c))
                cn = tuple(s//4 for s in v)
                d = [(sum(F[u[i]] for i in J)-F[s%4])%4 for J,s in zip(I,v)]
                brute[256*ci[cn]+int(np.dot(d,[64,16,4,1]))] += 1
            assert np.array_equal(n,brute)
        W[c] = n
        row = n[256*ci[c]:256*ci[c]+256]
        diag.append(np.count_nonzero(row))
        mins.append(int(row.min()))
        reach.append(np.count_nonzero(n))
    print("k",k,"diagonal defects min/max",min(diag),max(diag),
          "min diagonal path weight",min(mins),
          "reachable states min/max",min(reach),max(reach), flush=True)
```
