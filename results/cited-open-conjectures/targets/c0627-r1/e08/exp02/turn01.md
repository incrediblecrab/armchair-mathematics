```python
from itertools import product
from math import comb, prod
from collections import Counter
import numpy as np

q, target = 9, 45
vertices = list(product(range(2), repeat=5))
V = np.array([v for v in vertices if sum(v) == 3] +
             [v for v in vertices if sum(v) == 4][:3], dtype=np.int64)
assert len(V) == 13 and 9*8 + len(V) == 85
print("marks in mask order:", ["".join(map(str,v)) for v in V])

# H[n,s0,s1,...] counts indexed selections from the processed core.
# Fixing each leaf residue caps that leaf's independent choices by B.
B = max(sum(comb(16,i) for i in range(r,17,9)) for r in range(9))
assert 256*B**4 < 2**64
H = np.zeros((target+1,q), dtype=np.uint64)
for c in range(q):
    H[c,c] = comb(8,c)
for j in range(4):
    G = np.zeros(H.shape + (q,), dtype=np.uint64)
    for a,b in product(range(q), repeat=2):
        t = a+b
        G[t:,...,t%q] += (np.roll(H[:target+1-t], b, axis=1)
                           * np.uint64(comb(8,a)*comb(8,b)))
    H = G
for n in range(target+1):
    assert sum(map(int,H[n].flat)) == comb(72,n)

mask = np.arange(2**len(V))[:,None]
bits = (mask >> np.arange(len(V))) & 1
lengths = bits.sum(axis=1)
base = bits @ V
tag = bits @ (np.roll(V,-1,axis=1)*np.roll(V,-2,axis=1))
rows = []
firstmask = Counter()
for a in product(range(3), repeat=5):
    s = (base + 3*tag*np.array(a)) % 9
    h = H[(target-lengths, *((-s)%9).T)]
    good = np.flatnonzero(h)
    m = min(good, key=lambda i:(int(lengths[i]),int(i))) if len(good) else None
    depth = int(lengths[m]) if m is not None else -1
    N = sum(map(int,h))
    rows.append((N,a,len(good),depth,None if m is None else int(m)))
    firstmask[m] += 1
print("tables:",len(rows),"N=0:",sum(N==0 for N,*_ in rows))
print("records (N, a, #completing masks, minimum marks, example mask):")
print("untagged",rows[0],"\nminimum",min(rows),"\nmaximum",max(rows))
print("minimum-mark histogram",sorted(Counter(x[3] for x in rows).items()))
print("completing-mask range",min(x[2] for x in rows),max(x[2] for x in rows))

# Minimum subtotal for each mask over ALL possible shifts of its sum by 3W.
fiber_min = H.reshape((target+1,)+(3,3)*5).min(axis=(1,3,5,7,9))
lower = fiber_min[(target-lengths,*((-base)%3).T)]
univ = np.flatnonzero(lower)
print("arbitrary mark twists, untwisted core: universal masks by length",
      sorted(Counter(map(int,lengths[univ])).items()))
print("sum of maskwise lower bounds",sum(map(int,lower)))

def example(row):
    N, a, _, _, m = row
    if m is None:
        return
    l = int(lengths[m])
    s = list(map(int,(base[m]+3*tag[m]*np.array(a))%9))
    options = [range((-z)%9,17,9) for z in s[1:]]
    for L in product(*options):
        c = 45-l-sum(L)
        if not 0 <= c <= 8:
            continue
        lo = [max(0,t-8) for t in L]
        hi = [min(8,t) for t in L]
        for b in product(*(range(i,j+1) for i,j in zip(lo,hi))):
            if (s[0]+c+sum(b))%9:
                continue
            x = [c]+[u for t,v in zip(L,b) for u in (t-v,v)]
            total = [s[0]+c+sum(b)]+[z+t for z,t in zip(s[1:],L)]
            assert sum(x)+l==45 and all(z%9==0 for z in total)
            print("witness: a, selected mark indices, core counts, indexed profile weight:",
                  a,np.flatnonzero(bits[m]).tolist(),x,prod(comb(8,i) for i in x))
            return
    raise AssertionError("positive coefficient without witness")
example(rows[0])
example(min(rows))
```
