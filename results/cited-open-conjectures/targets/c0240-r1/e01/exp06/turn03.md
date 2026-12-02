```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod
import numpy as np

def rot(a,j):
    j %= 7
    return ((a << j) | (a >> (7-j))) & 127

def subs(a):
    while a:
        yield a
        a = (a-1) & original if False else a  # unused; see explicit loops below
        break

reps = [a for a in range(1,127) if all(a <= rot(a,j) for j in range(7))]
def cols_ok(a):
    k = a.bit_count()
    if k > 3:
        return cols_ok(127 ^ a)  # dual binary representation
    cols = [0]*7
    inside = [i for i in range(7) if a>>i&1]
    outside = [i for i in range(7) if not (a>>i&1)]
    for j,i in enumerate(inside):
        cols[i] = 1 << j
    for v in product(range(1,1<<k),repeat=len(outside)):
        for i,x in zip(outside,v):
            cols[i] = x
        for j in range(7):
            span = {0}
            for i in inside:
                x = cols[(i+j)%7]
                span |= {z^x for z in span}
            if len(span) < (1<<k):
                break
        else:
            return tuple(cols)
    raise AssertionError(a)

print("Single H-coset: all seven translates simultaneously binary bases:",
      [(a,cols_ok(a)) for a in reps],flush=True)

# r = number of nonempty, nonfull H-cosets of B.
# With a genuine orbit there is a bad h (B not contained in A+h).
# This forces a row of size <=4 with |row+{0,1,3}| >= |row|+2.
expansion = {a:(a|rot(a,1)|rot(a,3)).bit_count()-a.bit_count() for a in reps}
assert min(expansion.values()) >= 1
assert all(expansion[a]>=2 for a in reps if a.bit_count()<=4)
# Hence d=|A|-|B| >= r+1. Relative gain <= 4/2^d.
# Conditional on B, the six nonidentity primary shifts each need >=r extra bits.
# For two secondary shifts the sum of their extra-bit counts is >=r
# (triangle inequality for half the symmetric difference). At most one
# needs <ceil(r/2). Every allowed shift of a bad block needs >=1.
# Harris's inequality for decreasing failure events gives this lower bound.
loss5 = (1-F(1,32))**6 * (1-F(1,8))**6 / 2
assert loss5 > F(4,64)
print("All r>=5 excluded: relative loss >=",loss5,"while gain <=",F(4,64))

U = {}
Q = {}
for a in reps:
    v = [rot(a,i) for i in range(7)]
    u = [0]*128
    for i in range(1,128):
        u[i] = u[i&(i-1)] | v[(i&-i).bit_length()-1]
    U[a] = np.array([(x & ~a).bit_count() for x in u],dtype=np.int64)
    Q[a] = tuple((a & ~rot(u[11],h)).bit_count() for h in range(7))

sign = np.array([(-1)**i.bit_count() for i in range(128)],dtype=np.int64)
@lru_cache(None)
def secondary_lb(t,dist):
    # t=min_j |(B+s+jm)\B|. Rotate indices so the minimum is at j=0.
    return prod(1-F(1,1<<max(t,x-t)) for x in dist)

for r in range(1,5):
    totals = Counter()
    residual = Counter()
    worst_d = {}
    example = {}
    for aa in combinations_with_replacement(reps,r):
        q = tuple(map(sum,zip(*(Q[a] for a in aa))))
        maybe_bad = sum(1<<j for j in range(7) if q[j])
        if not maybe_bad:
            continue
        totals["potentially_genuine"] += 1
        e = sum(U[a] for a in aa)
        dist = tuple(int(e[1<<i]) for i in range(7))
        d0 = sum(expansion[a] for a in aa)
        den = 1 << (7*r)
        # Exact chance of no allowed primary witness given B, for every
        # mask of allowed primary witnesses simultaneously.
        fail = sign * np.left_shift(np.int64(1),7*r-e)
        for j in range(7):
            v = fail.reshape(-1,2,1<<j)
            v[:,1,:] += v[:,0,:]
        # M is exactly the set of bad blocks; a primary j is allowed in
        # block h iff h-j is not in M. q[h] upper bounds |B\(A+h)|.
        M = maybe_bad
        worst = F(0)
        while M:
            bad = [i for i in range(7) if M>>i&1]
            gain_times_2d = sum(1-F(1,1<<q[h]) for h in bad)
            num = max(int(fail[127 ^ sum(1<<((h-i)%7) for i in bad)])
                      for h in bad)
            assert num > 0
            worst = max(worst,gain_times_2d*den/num)
            M = (M-1)&maybe_bad
        # A necessary condition for a win is
        # 2^d * secondary_failure_lower_bound < worst.
        # t=0 already reduces to the single-coset binary bases above.
        for t in range(1,9):
            bound = worst/secondary_lb(t,dist)
            if (1<<d0) >= bound:
                continue
            residual[t] += 1
            dmax = ((bound.numerator-1)//bound.denominator).bit_length()-1
            if t not in worst_d or dmax>worst_d[t]:
                worst_d[t] = dmax
                example[t] = (aa,d0,dist)
    print("r",r,dict(totals),"surviving primary profiles by min secondary distance",
          dict(residual),"largest surviving d",worst_d,"example for t=1",example.get(1),
          flush=True)
```
