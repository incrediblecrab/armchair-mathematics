```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache

# One certificate can reject every threshold: bound the number of outsiders
# with >n/2 witnesses above, and the number of one-witness star members below.
# A one-witness star member is removed at every admissible threshold.

@lru_cache(None)
def row_hist(m, b):
    # Trace for the number of cyclic length-b windows in one binary row.
    width = m + 1
    trace = 0
    for start in range(b + 1):
        v = [0] * (b + 1)
        v[start] = 1
        for _ in range(m):
            v = [sum(v), *v[:b-1], (v[b-1] + v[b]) << width]
        trace += v[start]
    H = [(trace >> (width*j)) & ((1 << width)-1) for j in range(m+1)]
    assert sum(H) == 1 << m and sum(j*v for j,v in enumerate(H)) == m << (m-b)
    return H

@lru_cache(None)
def row_upper(m, b):
    # Every witness needs a long window. The rows are independent.
    n = 3*m
    H = row_hist(m, b)
    width = n+1
    poly = sum(v << (width*j) for j,v in enumerate(H)) ** 3
    return sum((poly >> (width*j)) & ((1 << width)-1)
               for j in range(n//2+1, n+1))

@lru_cache(None)
def coarse_loss_exponent(m, b):
    # Conditional on the fixed star, avoidance of other translates consists
    # of decreasing events. Harris gives the product lower bound. A nonzero
    # horizontal shift loses >=2 sites; a shift to other rows loses >=b.
    num = 3**(m-1) * ((1 << b)-1)**(2*m)
    den_exp = 2*(m-1) + 2*m*b
    return den_exp - (num.bit_length()-1)

def classify(m, a, b):
    n, k = 3*m, a+b
    h = n//2 + 1
    if n-k < h:
        return "no proper high set"
    e = coarse_loss_exponent(m,b)
    # Entropy of a uniform high set restricted to B is at most
    # 1+(1-h/n)*k, by translation invariance. Shearer's inequality gives
    # log2(number high) <= n/k+n-h.
    if (h-k-e)*k >= n:
        return "entropy"
    # If the three orientation counts sum to >=h, with each <=m, their
    # sum of pair products is >=m*(h-m) (concentrate counts to minimize).
    # Two distinct orientations have union size >=k+b.
    if ((h-m)*n << b) >= (3*m*(n-h) << e):
        return "orientation pairs"

    # Sharpen the Harris bound using every actual translate, including wraps.
    mask = (1 << m)-1
    A, B = (1 << a)-1, (1 << b)-1
    base = A | (B << m)
    ds = []
    for dx in range(m):
        rot = lambda x: ((x << dx) | (x >> (m-dx))) & mask
        for dy in range(3):
            T = (rot(A) << (dy*m)) | (rot(B) << (((dy+1)%3)*m))
            if dx or dy:
                ds.append((T & ~base).bit_count())
    num, den_exp = 1, 0
    for d, mult in Counter(ds).items():
        num *= ((1 << d)-1)**mult
        den_exp += d*mult
    loss = Fraction(num << (n-k), 1 << den_exp)
    loss = -(-loss.numerator // loss.denominator)
    # Translation invariance: at most (n-h)/n of all high sets are outsiders.
    added = row_upper(m,b)*(n-h)//n
    if added <= loss:
        return "exact row tail + Harris"
    return (m,a,b,loss,added)

counts = Counter()
remaining = []
for m in range(4,109):
    if m % 3 == 0:
        continue
    for b in range(3,m):
        for a in range(2,b):
            result = classify(m,a,b)
            if isinstance(result, tuple):
                remaining.append(result)
            else:
                counts[result] += 1
print("Exact certificates for all thresholds, m<=108:", dict(counts))
print("Unresolved by these sufficient bounds (m,a,b,loss lower,added upper):",
      len(remaining), remaining[:100])
print("Unresolved outside the first transfer scan:",
      [x[:3] for x in remaining if x[0] > {3:37,4:26,5:20,6:14,7:11,8:10}.get(x[2],0)][:150])

# Exact constant checks for extending these bounds to unbounded m.
print("Elementary rational inequalities:",
      (Fraction(3,4)*Fraction(7,8)**2)**6 > Fraction(1,2**5),
      (Fraction(3,4)*Fraction(255,256)**2)**9 > Fraction(1,2**4),
      Fraction(3,4)**7 > Fraction(1,2**3))
```
