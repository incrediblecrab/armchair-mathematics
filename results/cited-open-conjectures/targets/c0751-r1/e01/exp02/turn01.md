```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import pi, sin

p = 47
A = sorted({i*i % p for i in range(p)})
C = [[] for _ in range(p)]
for i, j in combinations(A, 2):
    C[(i+j) % p].append((i, j, min(j-i, p-j+i)))
print("base indices:", A)
print("histogram {chords per class: number of classes}:", dict(Counter(map(len, C))))

# Certify length enclosures. For x = 2 sin(k*pi/p), y = 2-x^2
# equals 2 cos(2*k*pi/p), so 1 + sum_{r=1}^{23} 2 cos(2*r*k*pi/p) = 0.
D = 10**12
def poly(t):
    y = 2 - Fraction(t, D)**2
    a, b, total = 2, y, 1
    for _ in range(p//2):
        total += b
        a, b = b, y*b-a
    return total

L = {}
for k in range(1, p//2+1):
    t = int(D*2*sin(pi*k/p))
    L[k] = (t-1, t+2)
    assert poly(t-1)*poly(t+2) < 0
    assert t-1 > (L[k-1][1] if k > 1 else 0)
# The polynomial in x^2 has degree 23, so the 23 disjoint positive
# sign-change intervals enclose exactly the desired roots, in order.

Q = 10**10
def ceildiv(n, d):
    return -((-n)//d)

def rescale(a, b, k, r):
    # Outward enclosure of [a,b] * length(k)/length(r).
    n, N = L[k]
    d, E = L[r]
    return ((a*n//E if a >= 0 else a*N//d),
            (ceildiv(b*N, d) if b >= 0 else ceildiv(b*n, E)))

def screen(anchor):
    # Q*h_i are real, not restricted to integers. Fix max h_i = 1.
    lo = {i: Q if i == anchor else 0 for i in A}
    hi = dict.fromkeys(A, Q)
    for sweep in range(1, 101):
        changed = False
        for c, chords in enumerate(C):
            for i, j, k in chords:
                for s in (1, -1):
                    a = lo[i] + (lo[j] if s == 1 else -hi[j])
                    b = hi[i] + (hi[j] if s == 1 else -lo[j])
                    options = []
                    # A zero difference gives two horizontal secants by itself.
                    if s == -1 and a <= 0 <= b:
                        options.append((0, 0))
                    for v, w, r in chords:
                        if v == i and w == j:
                            continue
                        for z, Z in ((lo[v]+lo[w], hi[v]+hi[w]),
                                     (lo[v]-hi[w], hi[v]-lo[w])):
                            u, U = rescale(z, Z, k, r)
                            for left, right in ((u, U), (-U, -u)):
                                left, right = max(a, left), min(b, right)
                                if left <= right:
                                    options.append((left, right))
                    # Each nonzero magnitude needs another chord: on the
                    # same chord, h_i+h_j > |h_i-h_j| for positive heights.
                    if not options:
                        return ("excluded", sweep, c, (i, j, s))
                    left = min(x for x, _ in options)
                    right = max(y for _, y in options)
                    old = lo[i], hi[i], lo[j], hi[j]
                    if s == 1:
                        bounds = left-hi[j], right-lo[j], left-hi[i], right-lo[i]
                    else:
                        bounds = left+lo[j], right+hi[j], lo[i]-right, hi[i]-left
                    l, u, m, n = bounds
                    lo[i], hi[i] = max(lo[i], l), min(hi[i], u)
                    lo[j], hi[j] = max(lo[j], m), min(hi[j], n)
                    if lo[i] > hi[i] or lo[j] > hi[j]:
                        return ("excluded", sweep, c, (i, j, s))
                    changed |= old != (lo[i], hi[i], lo[j], hi[j])
        if not changed:
            break
    return ("unresolved", sweep, [(i, lo[i], hi[i]) for i in A])

for i in A:
    print("maximum at", i, screen(i), flush=True)
```
