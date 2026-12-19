```python
from itertools import combinations, product
from math import gcd
import numpy as np

# Finite checks for a reduction valid at arbitrary even orders. In a single
# height class mod m, (horizontal parity, height lift bit) is a two-bit label.
for size in (3, 4):
    masks = []
    for labels in combinations(range(4), size):
        for length_parity in (0, 1):
            values = set()
            for u in product((0, 1), repeat=size):
                if sum(u) % 2 == length_parity:
                    v = 0
                    for bit, label in zip(u, labels):
                        if bit:
                            v ^= label
                    values.add(v)
            masks.append(sum(1 << v for v in values))
    assert set(masks) == {15}
    print("distinct labels, parity tables, attainable target masks:", size, len(masks), set(masks))

# Exceptional fifth length l<=6: four long fibres in two equal-direction
# pairs, each pair projecting to one point in a cyclic quotient of order n.
# After normalizing the pair images to 0,1, let b be the fifth image.
# r,t points are missing from the two pairs; r+t=l-1. The ordinary e=1
# witness works for t+1 <= b <= n-r. Swapping the two pairs handles the
# upper boundary. On the lower boundary b<=t, the following certificate
# only gets more room as n increases, since e*b is fixed.
edges = []
for r in range(6):
    for t in range(6-r):
        l = r+t+1
        for b in range(2, t+1):
            e = t//b + 1
            n = 28
            k0, k1 = e*(b-1), n-e*b
            assert 1 <= e <= l and 1 <= k0 < n-r and 1 <= k1 < n-t
            assert k0+k1+e == n and k1+e*b == n
            edges.append((r,t,b,e))
print("one-sided exceptional boundary cases, max e, attaining cases:",
      len(edges), max(x[-1] for x in edges), [x for x in edges if x[-1]==3])

def exact(n, L, a, h):
    # Independent pointwise subset count, tracking fifth occupancy separately.
    m = n//2
    pts = [[((v+2*j)%n, y) for j in range(l)] for l,v,y in zip(L,a,h)]
    assert len(set(sum(pts, []))) == 2*n+1
    d = np.zeros((n+1,n,n), dtype=object)
    d[0,0,0] = 1
    used = 0
    for row in pts[:4]:
        for x,y in row:
            stop = min(used+1,n)
            d[1:stop+1] += np.roll(d[:stop], (y,x), axis=(1,2))
            used += 1
    f = np.zeros((L[4]+1,n), dtype=object)
    f[0,0] = 1
    for j,(x,_) in enumerate(pts[4]):
        f[1:j+2] += np.roll(f[:j+1], x, axis=1)
    counts = [sum(f[e,x]*d[n-e,(-e*h[4])%n,(-x)%n] for x in range(n))
              for e in range(L[4]+1)]

    # Independent enumeration of the exact profile criterion.
    K = np.indices(tuple(l+1 for l in L[:3]),dtype=np.int32).reshape(3,-1)
    successes = []
    for e in range(L[4]+1):
        k3 = n-e-K.sum(axis=0)
        K4 = np.vstack((K,k3,np.full_like(k3,e)))
        ok = (k3>=0) & (k3<=L[3]) & ((np.array(h) @ K4)%n==0)
        P = np.array(a) @ K4
        B = (K4*(K4-1)//2).sum(axis=0)
        W = (K4*(np.array(L)[:,None]-K4)).sum(axis=0)
        successes.append(int(np.count_nonzero(ok & (P%2==0) & ((-(P//2)-B)%m<=W))))
    assert all(bool(x)==bool(y) for x,y in zip(counts,successes))
    print("n,L,a,h,orders:",n,L,a,h,tuple(n//gcd(n,y) for y in h))
    print("successful profiles by fifth occupancy:",successes)
    print("exact zero-sum subsets by fifth occupancy:",counts)

# An explicit pq-order slice, followed by a near-extremal two-row extension
# in which a zero sum really does need three points of the fifth fibre.
exact(70,(33,33,30,26,19),(12,51,2,3,20),(0,14,10,2,1))
exact(70,(35,35,35,30,6),(0,1,0,1,0),(0,0,1,1,2))
```
