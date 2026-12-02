```python
from itertools import product
from collections import Counter

def comps(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in comps(n-i,k-1):
                yield (i,)+tail

def tag_sizes(m):
    return {sum(y) for y in product(*(range(b+1) for b in m))
            if (y[1]+y[3])%4 == 0 and (y[2]+y[3])%2 == 0}

# Let C be the number of untagged q-blocks and V the sum of the six
# remainder deficits from q-1. For C<5 the fiber has (4-C)q+V+5 terms.
# Peel (4-C)q terms as zero-sum quartets, keeping them in q-blocks.
# If V>=q, peel one further q-block and finish using the C untagged blocks.
# Otherwise peel B=floor(V/4) additional quartets, leaving 5+v tags.
# There are now four whole q-blocks (tagged and untagged combined) in reserve.
# Any y in [1,q] formed from the residual tags and the B quartets works if
# the untagged representatives (5y,-y,-y,-y,-y,-2y) mod q fit their caps:
# y plus those representatives is a positive multiple of q and at most 5q.
# For the four equal coordinates take E_total=sum of their deficits,
# a sufficient (possibly stricter) bound. All three deficits sum to V.
#
# Count forbidden y by class mod 4. Writing the deficits as 4a+A,4e+E,8d+D,
# at most a+e+2d positive multiples of 4 can be forbidden, since 5 is
# invertible mod q. B of them are attainable. So only A+E+D=v<=3 is hard.
# In class c the union bound is then B plus the following residue extras.
# Test whether one class has more attainable sizes than this upper bound.
def extras(c,A,E,D):
    return int(0 < (-5*c)%4 <= A) + int(0 < c%4 <= E) + 2*int(0 < (2*c)%8 <= D)

sizes = {m: tag_sizes(m) for v in range(4) for m in comps(5+v,4)}
for B in (0,1,2,3,4,5):
    # q>=8, multiple of eight, V<q. Worst clipping is at the smallest q.
    # This cardinality test needs no actual q or invertibility beyond clipping.
    fail = Counter()
    examples = []
    for v in range(4):
        qmin = 8*((4*B+v)//8+1)
        for A,E,D in comps(v,3):
            for m in comps(5+v,4):
                ys = {s+4*j for s in sizes[m] for j in range(B+1)
                      if 1 <= s+4*j <= qmin}
                margin = [sum(y%4==c for y in ys)-B-extras(c,A,E,D)
                          for c in range(4)]
                if max(margin) <= 0:
                    fail[(v,A,E,D)] += 1
                    if len(examples)<8:
                        examples.append((m, sorted(sizes[m]), (A,E,D), margin))
    print("B",B,"unresolved counting tests",sum(fail.values()),
          "breakdown",dict(fail),"examples",examples,flush=True)
```
