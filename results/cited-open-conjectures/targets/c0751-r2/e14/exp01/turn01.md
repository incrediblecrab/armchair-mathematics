```python
from itertools import permutations, product, combinations
from collections import Counter
from fractions import Fraction as Q

# Sort the layers by height. For gap i, the polygon of maximal horizontal
# slopes is (conv(T[i+1]) - conv(T[i])) / gap[i]. Encode its edge normals
# by (orientation class, sign). Distinct slots have disjoint normal sets
# because the two orientations differ modulo 60 degrees. Within a slot,
# the edge lengths add, with positive coefficients.
words = sorted(set(permutations("AABB")))
total = Counter()
for word in words:
    counts = Counter()
    for signs in product((1, -1), repeat=4):
        slots = [((word[i], -signs[i]), (word[i+1], signs[i+1]))
                 for i in range(3)]
        matches = [(i, j) for i, j in combinations(range(3), 2)
                   if set(slots[i]) == set(slots[j])]
        if not matches:
            counts["no equal polygon possible"] += 1
            continue
        assert matches == [(0, 2)]
        if slots[0] == slots[2]:
            assert word[:2] == word[2:] and signs[:2] == signs[2:]
            counts["positive homothety"] += 1
        else:
            assert slots[0] == slots[2][::-1]
            assert word[:2] == word[2:][::-1]
            assert signs[:2] == tuple(-v for v in signs[2:][::-1])
            counts["negative homothety"] += 1
        # Both slots are distinct: equality of polygons fixes BOTH radii
        # ratios to gap[2]/gap[0], including in the reversed order.
        assert len(set(slots[0])) == 2
    total.update(counts)
    print("".join(word), dict(counts))
print("all signed orders:", dict(total))

# Direct projection checks on the two residual types. Horizontal coordinates
# (x,y) denote x+y*omega. F=2*Re is the exact functional 2*x-y.
def tri(a, h):
    x, y = a
    out = []
    for _ in range(3):
        out.append((x, y, h))
        x, y = -y, x-y
    return out

def F(p):
    return 2*p[0]-p[1]

T = tri((1, 0), 0) + tri((3, 1), 1)
for lam, c in [(2, 5), (-2, 7)]:
    U = [(lam*x, lam*y, c+lam*h) for x,y,h in T]
    z = max(Q(F(a)-F(b), b[2]-a[2]) for a in T for b in U)
    L = {F(p)+z*p[2] for p in T}
    R = {F(p)+z*p[2] for p in U}
    assert max(L) == min(R) and len(L & R) == 1
    assert len(L | R) == 2*len(L)-1
    print("lambda, translation, normal=(2,0,z), z, m_T, m_S:",
          lam, c, z, len(L), len(L | R))

# Include every possible internal projection coincidence at first contact:
# a partition of the six lower sites into q scalar levels is duplicated in
# the homothetic upper block, with just the two contacting levels identified.
def partitions(seq=(0,)):
    if len(seq) == 6:
        yield seq
    else:
        for i in range(max(seq)+2):
            yield from partitions(seq+(i,))

for sign in (1, -1):
    hist = Counter()
    for part in partitions():
        q = max(part)+1
        upper = [q-1+i if sign == 1 else 2*q-2-i for i in part]
        m = len(set(part) | set(upper))
        assert m == 2*q-1 and m % 2 == 1
        hist[m] += 1
    print("contact m : partition count, sign", sign, sorted(hist.items()))
```
