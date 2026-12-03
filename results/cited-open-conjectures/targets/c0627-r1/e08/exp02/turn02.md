```python
from itertools import product
from math import comb
import numpy as np

# H_m[n,s] counts indexed n-term selections from m-1 copies of each
# unshifted core type. Coordinate order: center, then leaves 1 through 4.
def core(m):
    cap = m - 1
    B = max(sum(comb(2*cap, i) for i in range(r, 2*cap+1, m))
            for r in range(m))
    assert 2**cap * B**4 < 2**64
    H = np.zeros((cap+1,m), dtype=np.uint64)
    for c in range(m):
        H[c,c] = comb(cap,c)
    for _ in range(4):
        G = np.zeros((len(H)+2*cap, *H.shape[1:], m), dtype=np.uint64)
        for a,b in product(range(m), repeat=2):
            t = a+b
            G[t:t+len(H),...,t%m] += (
                np.roll(H,b,axis=1) * np.uint64(comb(cap,a)*comb(cap,b)))
        H = G
    for n,h in enumerate(H):
        assert sum(map(int,h.flat)) == comb(9*cap,n)
    return H

C = {}
for m in (3,9):
    H = core(m)
    C[m] = list(map(int,H.reshape(len(H),-1).min(axis=1)))
    print("modulus",m,"full lengths and exact minimum indexed coefficients:",
          [(i,v) for i,v in enumerate(C[m]) if v])
    mid = 9*(m-1)//2
    print("middle length",mid,"covered",np.count_nonzero(H[mid]),"of",m**5,
          "argmin",np.unravel_index(H[mid].argmin(),H[mid].shape))
    del H

# Reserve two indexed copies of each heavy type for D. Split the remaining
# q-3 copies into (q/3-1) disjoint triples. A triple of g=v+(q/3)W
# sums to 3v mod q. The low terms need only cancel the marks mod 3;
# after division by 3 the triples must realize one target in C_(q/3)^5.
for q in (9,27):
    m, M = q//3, q+4
    u0,t0 = 9,9*(m-1)//2
    l0 = 5*q-u0-3*t0
    assert 0 <= l0 <= M and 9*(q-1)+M == 10*q-5
    summands = [(comb(M,l)*v*w,l,u,t)
                for u,v in enumerate(C[3]) if v
                for t,w in enumerate(C[m]) if w
                for l in [5*q-u-3*t] if 0 <= l <= M]
    print("q",q,"marks",M,"middle certificate (marks,low,triples)",
          (l0,u0,t0),"middle lower bound",comb(M,l0)*C[3][u0]*C[m][t0])
    print("all disjoint full-layer bounds: #layers",len(summands),
          "sum",sum(z[0] for z in summands),"largest (bound,l,u,t)",max(summands))
```
