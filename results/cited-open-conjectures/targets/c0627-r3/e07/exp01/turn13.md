```python
from itertools import combinations
from math import comb
import numpy as np

# Audit the passage from divided labels back to the paper's indexed
# counts on actual 42-term sequences. Encode a point as p + (e << 6),
# meaning the coordinate vector p + 2e modulo 4, with p,e bitmasks.
def add(x, y):
    return (x ^ y) ^ ((x & y & 63) << 6)

def neg(x):
    return x ^ ((x & 63) << 6)

def pack(points):
    v = 0
    for x in points:
        v = add(v, x)
    return v

def realize(A, B, Q, d):
    eq = [(0, a << 6) for a in A]
    rem = set(range(64))
    off = []
    for b in B:
        p = min(rem)
        rem.difference_update((p, p ^ d))
        off.append((p, add(d | (b << 6), neg(p))))
    planes = []
    for q in Q:
        a, b, c, e = next((a,b,c,a^b^c) for a,b,c in combinations(sorted(rem),3)
                          if a^b^c > c and a^b^c in rem)
        rem.difference_update((a,b,c,e))
        planes.append((a,b,c,add(q << 6, neg(pack((a,b,c))))))
    singles = sorted(rem)[:42 - 2*len(A) - 2*len(B) - 4*len(Q)]
    assert [pack(t) for t in eq] == [a << 6 for a in A]
    assert [pack(t) for t in off] == [d | (b << 6) for b in B]
    assert [pack(t) for t in planes] == [q << 6 for q in Q]
    S = [v for t in eq + off + planes for v in t] + singles
    assert len(S) == 42
    assert sum(sum(x & 63 == p for x in S)//2 for p in range(64)) == len(A)
    return eq, off, planes, singles, S

axis = np.arange(4096, dtype=np.int64)
assert comb(42,21) < 2**63

def counts(factors, budget):
    # A choice is (number of original indices, group sum, number of
    # partial/single terms). The empty choice is implicit. Updating
    # from the old array counts equal-valued indexed options separately.
    D = np.zeros((budget+1,41,4096), dtype=np.int64)
    D[0,0,0] = 1
    for options in factors:
        E = D.copy()
        for w,g,j in options:
            if j <= budget:
                E[j:,w:,:] += np.take(D[:budget+1-j,:41-w,:],
                                       add(axis,neg(g)), axis=2)
        D = E
    return tuple(int(D[:,w,0].sum()) for w in (8,24,40))

def unrestricted(S):
    return counts([[(1,x,0)] for x in S],0)

F = (0,0,0,1,2,4,8,16,32)
tests = [
    ((1,7,11,19,35), F, (63,62), 1),
    ((3,7,11,19,35), F, (62,61), 3),
    ((1,2,4,8,16,32,1,1), (0,0,0,3,9,12), (7,15), 1),
]
for A,B,Q,d in tests:
    eq,off,planes,singles,S = realize(A,B,Q,d)
    factors = [[(2,pack(t),0)] for t in eq]
    factors += [[(2,pack(t),0),(1,t[0],1),(1,t[1],1)] for t in off]
    factors += [[(4,pack(t),0)] for t in planes]
    factors += [[(1,x,1)] for x in singles]
    block, reopened, full = counts(factors,0), counts(factors,4), unrestricted(S)
    assert block == (0,0,0) and any(reopened) and full[1] > 0
    assert all(x <= y for x,y in zip(reopened,full))
    print("m,d",len(A),d,"(N8,N24,N40): packed",block,
          "at most four partial/single terms",reopened,"unrestricted",full)
    print("  original 42 encoded terms",S)

basis = [1 << i for i in range(6) for _ in range(3)]
for z in (23,24):
    result = unrestricted([0]*z + basis)
    expected = tuple(comb(z,w) if w<=z else 0 for w in (8,24,40))
    assert result == expected
    print("sharpness control: zeros",z,"length",z+18,"unrestricted",result)
```
