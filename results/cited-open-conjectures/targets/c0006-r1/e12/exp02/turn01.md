```python
from itertools import product, combinations
from math import factorial, prod
import numpy as np

w = (5, 6, 6, 4, 2, 1, 2, 4)
red = np.array([[(i-j) % 8 in (1, 4, 7) for j in range(8)]
                for i in range(8)], dtype=np.int16)
blue = 1 - red
assert sum(w[i]*w[j]*red[i,j] for i,j in combinations(range(8),2)) == 174
assert not any(red[i,j] and red[j,k] and red[i,k]
               for i,j,k in combinations(range(8),3))

# At any cut, take arbitrary subsets of m left and r right vertices.
# From the blue cross edges remove the leftmost incident edge per column,
# then the rightmost surviving edge per row, alternating for 11 rounds.
# A surviving edge after 11 rounds extends backwards to a blue AP13.
# The odd rounds remove at most r,r-1,...,r-5; the even ones at most
# m-1,...,m-5. Thus for m>=7, r>=6, red >= (m-6)(r-5).
states = np.array(list(product(*(range(a+1) for a in w))), dtype=np.int16)
n = len(states)
right = np.array(w, dtype=np.int16) - states
ok = np.ones(n, dtype=bool)
for mask in range(1,256):
    ids = np.flatnonzero(ok)
    left = states[ids] * np.array([(mask >> t) & 1 for t in range(8)],
                                  dtype=np.int16)
    m = left.sum(axis=1)
    # Choose all right vertices with positive marginal contribution to
    # (m-6)(r-5) - red. A positive violation itself guarantees r>=6.
    excess = (np.maximum(left @ blue - 6, 0) * right[ids]).sum(axis=1) - 5*(m-6)
    ok[ids[(m >= 7) & (excess > 0)]] = False

stride = [prod(a+1 for a in w[t+1:]) for t in range(8)]
F, G = [0]*n, [0]*n
F[0] = G[-1] = 1
for i in range(1,n):
    if ok[i]:
        F[i] = sum(F[i-s] for s,a in zip(stride,states[i]) if a)
for i in range(n-2,-1,-1):
    if ok[i]:
        G[i] = sum(G[i+s] for t,s in enumerate(stride) if states[i,t] < w[t])
assert F[-1] == G[0]
print("total words:", factorial(30)//prod(factorial(a) for a in w))
print("cut-admissible words:", F[-1])
print("depth, admissible states, reachable from start, on complete route:")
for d in range(31):
    ids = np.flatnonzero((states.sum(axis=1)==d) & ok)
    print(d, len(ids), sum(bool(F[i]) for i in ids),
          sum(bool(F[i] and G[i]) for i in ids))

if 0 < F[-1] <= 100000:
    def longest(word):
        # For a blue outer edge i,j compute both possible traversal directions.
        # h[i,j] starts at i then j; l[i,j] starts at j then i.
        N = len(word)
        h, l = [[0]*N for _ in word], [[0]*N for _ in word]
        for gap in range(1,N):
            for i in range(N-gap):
                j = i+gap
                if blue[word[i],word[j]]:
                    h[i][j] = 1 + max([1]+[l[k][j] for k in range(i+1,j)])
                    l[i][j] = 1 + max([1]+[h[i][k] for k in range(i+1,j)])
        return max(map(max,h))
    hist = {}
    def visit(i, word):
        if i == n-1:
            v = longest(word)
            hist[v] = hist.get(v,0)+1
            if v <= 12 and hist[v]==1:
                print("CANDIDATE", ''.join(map(str,word)), v, flush=True)
            return
        for t,s in enumerate(stride):
            if states[i,t] < w[t] and G[i+s]:
                visit(i+s,word+[t])
    visit(0,[])
    print("longest forward blue AP histogram:",hist)
```
