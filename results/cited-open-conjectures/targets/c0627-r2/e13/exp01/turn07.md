```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import factorial, prod
import numpy as np

# Test the remaining heavy templates using one or two actual light packets.
# A reserve of <=17 packets whose nine-packet sums contain a LINEAR
# 4-space U suffices: after reserving them, at least 34 terms remain.
# D((C9^5/3U) x C9)=25 forces 9 or 18 from 25; after a 9 there
# are still 25, so we obtain 18 modulo 3U. Nine packets cancel its sum.
V = np.array(list(product(range(3), repeat=5)), dtype=np.int16)
powers = np.array([81,27,9,3,1])
minus = ((V[None,:,:] - V[:,None,:]) % 3) @ powers
plus = ((V[None,:,:] + V[:,None,:]) % 3) @ powers

def mask(x):
    return int.from_bytes(np.packbits(x, bitorder="little").tobytes(), "little")

planes = [mask((V @ a) % 3 == 0) for a in V[1:] if a[np.flatnonzero(a)[0]] == 1]
assert len(planes) == 121
ALL = (1 << 243) - 1

def shifted_layers(labels):
    d = np.zeros((11,243), dtype=np.bool_)
    d[0,0] = True
    for x in labels:
        d[1:] |= d[:-1,minus[x]]
    return [[mask(row) for row in layer[minus]] for layer in d]

def has_plane(S):
    return (S & 1) and S.bit_count() >= 81 and any(S & p == p for p in planes)

def templates(H,h):
    b,s = h+1,H-h-1
    rows = list(product(range(3),repeat=s))
    index = {x:i for i,x in enumerate(rows)}
    for pref in combinations_with_replacement(range(len(rows)),b-1):
        last = tuple((1-sum(rows[i][k] for i in pref))%3 for k in range(s))
        if index[last] < pref[-1]:
            continue
        I = pref+(index[last],)
        Y = np.array([rows[i] for i in I])
        # Every previously unresolved template had no six-packet zero.
        if any(np.sum((-Y @ z)%3) + sum(z) == 6 for z in rows[1:]):
            continue
        X = np.column_stack((np.eye(b,dtype=int),Y))[1:].T
        labels = list(map(int,X @ powers[:h]))
        weight = factorial(b)//prod(factorial(n) for n in Counter(I).values())
        yield labels, weight

for H,h,expected in [(7,4,110),(7,5,87),(8,5,780)]:
    totals = Counter()
    ranges = []
    for labels,w in templates(H,h):
        packets = labels*2
        B = shifted_layers(packets)
        if any(B[k][0] == ALL for k in range(2*H-10,11)):
            continue
        totals["heavy templates"] += w
        # A full k-layer can be padded using 10-k fixed packets outside
        # this prefix, since there are at least 20 packets altogether.
        bad1 = []
        for x in range(243):
            if any(B[k][0] | B[k-1][x] == ALL for k in range(2*H+1-10,11)):
                continue
            if has_plane(B[9][0] | B[8][x]):
                continue
            bad1.append(x)
        totals["one-light misses"] += w*len(bad1)

        # With 18 available packets drop one heavy packet to respect the
        # 17-packet limit; dropping a light was already tested above.
        if 2*H+2 <= 17:
            small = [B]
        else:
            small = []
            for t in set(labels):
                L = packets.copy()
                L.remove(t)
                small.append(shifted_layers(L))
        n2 = 0
        for i,x in enumerate(bad1):
            for y in bad1[i:]:
                z = plus[x,y]
                if any(B[k][0] | B[k-1][x] | B[k-1][y] | B[k-2][z] == ALL
                       for k in range(2*H+2-10,11)):
                    continue
                if any(has_plane(A[9][0] | A[8][x] | A[8][y] | A[7][z])
                       for A in small):
                    continue
                n2 += 1 if x==y else 2
        totals["ordered two-light misses"] += w*n2
        ranges.append((len(bad1),n2))
    assert totals["heavy templates"] == expected
    print("(heavy,rank)", (H,h), "residual heavy templates", expected,
          "one-light misses / tested", (totals["one-light misses"], expected*243),
          "two-light misses / tested", (totals["ordered two-light misses"], expected*243**2),
          "orbitwise (one-light misses, ordered two-light misses)", sorted(ranges),
          flush=True)
```
