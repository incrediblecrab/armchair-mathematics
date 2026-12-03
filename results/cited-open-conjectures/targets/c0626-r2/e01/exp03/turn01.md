```python
from itertools import product
from math import comb
import numpy as np

def compositions(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            for c in range(n - a - b + 1):
                yield (a, b, c, n - a - b - c)

# Short control: only x0 and x1 can be nonzero.
def short_count(q):
    total = 0
    for i, j in product(range(q), range(3)):  # q-1 pairs of label (1,0), two of (1,1)
        if (i + j) % q:
            continue
        for x1 in range(q - 2):
            x0 = 3*q - 2*(i + j) - x1
            if 0 <= x0 <= 3*q - 1 and (j + x1) % q == 0:
                total += comb(q-1, i)*comb(2, j)*comb(3*q-1, x0)*comb(q-3, x1)
    return total

for q in (4, 8, 16, 32, 64):
    print("short control: q, length, N_3q =", q, 6*q-2, short_count(q))

# Exhaust all full-length parameters at q=4, counting indexed subsequences.
q = 4
caps = list(compositions(4*q-3))
xs = [x for t in range(q+2) for x in compositions(3*q-2*t)]
# W[c,x] counts indexed core selections. All counts fit int64 at length 23.
W = np.array([[comb(c[0],x[0])*comb(c[1],x[1])*comb(c[2],x[2])*comb(c[3],x[3])
               for x in xs] for c in caps], dtype=np.int64)
X = np.array(xs, dtype=np.int64)
t = (3*q-X.sum(axis=1))//2
m = X[:,2]+X[:,3]
params = list(product(range(2,q), range(q), range(q), range(q)))
P = np.zeros((len(xs),len(params)), dtype=np.int64)
for col, (b,h,d,s) in enumerate(params):
    j = (-X[:,1]-d*m-s*X[:,3]) % q  # unique possible j since b < q
    i = t-j
    ok = ((t+h*m)%q == 0) & (j <= b) & (i >= 0) & (i <= q+1-b)
    for row in np.flatnonzero(ok):
        P[row,col] = comb(q+1-b,int(i[row]))*comb(b,int(j[row]))
N = W @ P
for b in range(2,q):
    cols = [k for k,p in enumerate(params) if p[0] == b]
    V = N[:,cols]
    r,k = np.unravel_index(V.argmin(),V.shape)
    print("full q=4:", dict(b=b, tested=V.size, zero=int((V==0).sum()),
          minimum=int(V[r,k]), minimizers=int((V==V[r,k]).sum()),
          example=(params[cols[k]],caps[r])))
```
