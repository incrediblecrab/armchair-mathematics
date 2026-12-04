```python
from itertools import combinations
from math import comb
from collections import Counter
import numpy as np

# Exhaust all automorphic basis pairs of C2 + C4^3, quotienting only
# by permutations of the three high-order columns of the second basis.
q = 4
d = (2, 4, 4, 4)
D = 1 + sum(n-1 for n in d)
def bits(u):
    return [(u >> j) & 1 for j in range(3)]
def coords(s, u, v):
    return (s, *(a + 2*b for a,b in zip(bits(u), bits(v))))
def key(s,u,v):
    return s + 2*u + 16*v
def lengths(z):
    out = []
    for mark in range(2):
        digits = [(a-mark) % n for a,n in zip(z,d)]
        w = 1
        for a,n in zip(digits,d):
            w *= comb(n-1,a)
        out.append((sum(digits)+mark,w))
    return out
L = [lengths(coords(i&1,(i>>1)&7,i>>4)) for i in range(128)]
W = np.array([[sum(wx*wy for lx,wx in L[x] for ly,wy in L[y] if ly==lx+1)
               for x in range(128)] for y in range(128)], dtype=np.int64)
# A lift is encoded by nine high bits of the 3x3 block, then the
# three top-row bits, then three bits of the short column's long part.
codes = np.arange(1<<15)
H = np.zeros((8,1<<15),dtype=np.int16)
top = np.zeros((8,1<<15),dtype=np.int16)
for u in range(1,8):
    j = (u & -u).bit_length()-1
    H[u] = H[u^(1<<j)] ^ ((codes>>(3*j))&7)
    top[u] = top[u^(1<<j)] ^ ((codes>>(9+j))&1)
short = (codes>>12)&7
hist = Counter()
best = None
def matrix(cols, code):
    return [[1]+bits((code>>9)&7)] + [
        [2*((code>>(12+i))&1)] +
        [((col>>i)&1) + 2*((code>>(3*j+i))&1) for j,col in enumerate(cols)]
        for i in range(3)]
for cols in combinations(range(1,8),3):
    if cols[0]^cols[1]^cols[2] == 0:
        continue
    low, carry = [], []
    for u in range(8):
        t = [sum(bits(u)[j]*bits(cols[j])[i] for j in range(3)) for i in range(3)]
        low.append(sum((a%2)<<i for i,a in enumerate(t)))
        carry.append(sum((a//2)<<i for i,a in enumerate(t)))
    N = np.zeros(len(codes),dtype=np.int64)
    for s in range(2):
        for u in range(8):
            tab = np.array([[sum(W[key(s,u,v), key(o,low[u],low[v]^h)]
                                  for v in range(8)) for h in range(8)]
                            for o in range(2)])
            N += tab[s^top[u], H[u]^carry[u]^(short if s else 0)]
    vals, counts = np.unique(N, return_counts=True)
    hist.update({int(v):6*int(c) for v,c in zip(vals,counts)})
    a = int(N.argmin())
    if best is None or int(N[a]) < best[0]:
        best = (int(N[a]),matrix(cols,a))
assert hist.total()==5505024
def direct(P):
    from collections import defaultdict
    seq = []
    for B in (np.eye(4,dtype=int), np.array(P)):
        for j,n in enumerate(d):
            seq.extend([tuple(B[:,j])]*(n-1))
        seq.append(tuple(B.sum(axis=1)%d))
    dp = [defaultdict(int) for _ in range(D+2)]
    zero = (0,)*4
    dp[0][zero]=1
    for i,g in enumerate(seq):
        for k in range(min(D,i),-1,-1):
            for z,c in dp[k].items():
                dp[k+1][tuple((a+b)%n for a,b,n in zip(z,g,d))]+=c
    return dp[D+1][zero]
assert direct(best[1])==best[0]
print("G =", d, "D =",D, "target =",D+1, "ordered automorphisms =",hist.total())
print("N=0:",hist[0], "min N and matrix (columns are basis):", best)
print("lowest indexed N and frequencies:", sorted(hist.items())[:12])
print("largest N and frequency:", max(hist),hist[max(hist)],"distinct counts:",len(hist))
```
