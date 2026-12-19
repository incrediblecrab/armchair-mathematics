```python
from itertools import product
from math import comb, prod

# All eight final restrictions have C = C0 + 2*h*e5^T (mod 4),
# where C0 has binary columns 1,2,4,8,23. At x=(0,2e1+4t)
# the short image is 2b. Restrict t5=b (mod 2): the contribution
# from h is then a constant 8*b*h, absorbable into the free offset 8j.
def bits(k):
    return tuple((k >> i) & 1 for i in range(5))

def lengths_and_counts(a, l):
    for v in (0, 1):
        m0 = (a-v) % 4
        m = tuple((d-v) % 16 for d in l)
        yield v+m0+sum(m), comb(3,m0)*prod(comb(15,k) for k in m)

for b in (0,1):
    totals = [0]*32
    witness_masks = {}
    for t in product(range(4), repeat=5):
        if t[4] % 2 != b:
            continue
        l = tuple(2*(i==0)+4*t[i] for i in range(5))
        x = tuple(lengths_and_counts(0,l))
        # Column 23 replaces e5 by e1+e2+e3+e5.
        base = tuple(l[i] + (l[4] if i<3 else 0) for i in range(5))
        mask = 0
        for j in range(32):
            y = tuple((d+8*k)%16 for d,k in zip(base,bits(j)))
            # Remove length m from M(A), add length m+1 from A.
            # Each indexed 80-selection is counted at a unique x in this orientation.
            n = sum(cx*cy for k,cy in lengths_and_counts(2*b,y)
                    for m,cx in x if k==m+1)
            totals[j] += n
            if n:
                mask |= 1<<j
        if mask:
            witness_masks[t] = mask
    missing = [j for j,n in enumerate(totals) if not n]
    print("b =", b, "missing offsets =",missing,
          "exact min/max indexed slice contribution =",min(totals),max(totals),
          "minimizers =", [j for j,n in enumerate(totals) if n==min(totals)])
    left = (1<<32)-1
    chosen = []
    while any(m & left for m in witness_masks.values()):
        t = max(witness_masks, key=lambda t:(witness_masks[t]&left).bit_count())
        m = witness_masks[t]
        chosen.append((t,format(m,"08x")))
        left &= ~m
    print("cover (t, mask of offsets with an oriented witness):",chosen)
```
