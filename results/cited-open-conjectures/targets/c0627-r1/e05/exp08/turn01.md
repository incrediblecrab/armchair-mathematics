```python
from itertools import product
from math import comb, prod

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

# Select two copies of mark (i,j), no other marks. Block order:
# left origin, e1, e2, right origin, f1, f2, f3.
def certificate(i, j, tau, eps):
    a = 2 + (2*tau - 2) % 16
    b = 18 - a
    pairs = ([(a-1, 1)]
             + [(15, 15) if h == i else (15, 1) for h in range(2)]
             + [(b-1, 1)]
             + [(14, 0) if h == j else (15, 1) for h in range(3)])
    caps = [3, 15, 15, 4, 15, 15, 15]
    assert all(0 <= l <= 15 and 0 <= u <= c for (l, u), c in zip(pairs, caps))
    n = [l+u for l, u in pairs]
    coords = ([n[1+h] + 2*(h == i) for h in range(2)]
              + [n[4+h] + 2*(h == j) for h in range(3)]
              + [sum(n[3:]) + 2*tau,
                 sum(u*(1 if h in (0, 3) else 8) for h, (_, u) in enumerate(pairs))
                 + 2*(-1 + 8*eps)])
    assert sum(n) + 2 == 112 and all(x % 16 == 0 for x in coords)
    ways = C(5, 2) * prod(C(15, l)*C(c, u) for (l, u), c in zip(pairs, caps))
    return pairs, coords, ways

# Independently count the entire slice with exactly two copies of (0,0)
# and no other marks. Row/column permutations give the other five slices.
def repeat_slice(tau):
    ans = 0
    for ns in product((14, 30), (0, 16), (14, 30), (0, 16), (0, 16)):
        # Nonorigin height-eight count must be even: the two height-one
        # terms cancel the two -1's, and the repeated bit contributes 16*eps.
        even, odd = 1, 0
        for n in ns:
            parity = [0, 0]
            for u in range(max(0, n-15), min(15, n)+1):
                parity[u % 2] += C(15, u)*C(15, n-u)
            e, o = parity
            even, odd = even*e + odd*o, even*o + odd*e
        for b in range((-sum(ns[2:]) - 2*tau) % 16, 20, 16):
            a = 110 - sum(ns) - b
            for u in range(3):
                v = 2-u
                ans += C(5, 2)*even*C(3, u)*C(15, a-u)*C(4, v)*C(15, b-v)
    return ans

slices = [repeat_slice(t) for t in range(16)]
weights = []
for i, j, t, e in product(range(2), range(3), range(16), range(2)):
    _, _, w = certificate(i, j, t, e)
    assert 0 < w <= slices[t]
    weights.append(w)

print("length:", 7*15 + 5*15 + 3 + 4 + 6*5)
print("local cases verified:", len(weights), "full tag/bit tables covered:", 32**6)
print("example (i=j=tau=eps=0), pairs, coordinate sums, indexed ways:", certificate(0,0,0,0))
print("minimum explicit-profile weight:", min(weights))
print("exact repeated-mark slice counts, tau=0..15:", slices)
print("uniform lower bound from six disjoint repeated-mark slices:", 6*min(slices))
```
