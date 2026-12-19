```python
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import isqrt, prod
from collections import defaultdict
from sympy import factorint

def square(n):
    return n >= 0 and isqrt(n)**2 == n

@lru_cache(None)
def squarefree_part(n):
    return prod(int(p) for p, k in factorint(n).items() if k % 2)

reps = [(33, 4), (32, 9), (31, 12), (24, 23)]
pairs = [((91, 1), (89, 19)), *combinations(reps, 2)]
gaps = [d for d in range(-69, 70) if d]
anchors = defaultdict(int)
four_mask = (1 << len(pairs)) - 1

for i, ((x, y), (z, w)) in enumerate(pairs):
    S = x*x + y*y
    assert S == z*z + w*w
    A, F = x*x-y*y, z*z-w*w
    for s, t in product((1, -1), repeat=2):
        B, G = 2*s*x*y, 2*t*z*w
        det = abs(A*G-B*F)
        assert det
        for d, e in product(gaps, repeat=2):
            if (d-e) % 2:
                continue
            C, D = e*A-d*F, e*B-d*G
            h = isqrt(C*C+D*D)
            if h*h != C*C+D*D:
                continue
            M = max(abs(d), abs(e))
            # The positive-step direction has q/(u²+v²) = det/h.
            # Thus the greatest anchor divided by q is exactly H.
            H = (Fraction(S*h, det) + M)/2
            P, T = H.numerator, H.denominator
            f = squarefree_part(P)
            step, hi = f*T, f*P
            lo = hi - M*step
            offsets = {(M+v)//2 for v in (d, -d, e, -e)}
            assert all(square(lo+j*step) for j in offsets)
            # gcd(lo,step)=f is squarefree; these coordinates remove
            # every common integer square factor, even across seed pairs.
            flag = 1 << (i if len(offsets) == 4 else i+len(pairs))
            anchors[lo, step, M] |= flag

prepared = []
for (lo, step, M), flag in anchors.items():
    first = M-69
    pref = [0]
    for j in range(first, 70):
        pref.append(pref[-1] + square(lo+j*step))
    prepared.append((lo, step, M, flag, first, pref))

total = total_four = total_wins = 0
for n in range(6, 71):
    benchmark = sum(square(1+24*j) for j in range(n))
    windows = {}
    for lo, step, M, flag, first, pref in prepared:
        for j in range(M+1-n, 1):
            k = j-first
            count = pref[k+n]-pref[k]
            key = (step, lo+j*step)
            prev = windows.get(key)
            if prev is not None:
                assert prev[0] == count
            windows[key] = (count, flag | (prev[1] if prev else 0))
    total += len(windows)
    total_four += sum(bool(flags & four_mask) for count, flags in windows.values())
    for (q, a), (count, flags) in windows.items():
        if count > benchmark:
            total_wins += 1
            if total_wins <= 3:
                print("WIN", (n, q, a), "benchmark", benchmark, "hits",
                      [(j, isqrt(a+j*q)) for j in range(n) if square(a+j*q)])
    if n in (55, 56, 57, 69, 70):
        ties = defaultdict(list)
        best_other = -1
        for (q, a), (count, flags) in windows.items():
            if not (flags & four_mask):
                continue
            shift, residue = divmod(a, q)
            if (q, residue) not in ((24, 1), (120, 1)):
                best_other = max(best_other, count)
            if count == benchmark:
                ties[q, residue].append(shift)
        print("N", n, "benchmark", benchmark,
              "distinct four-anchor ties by (step,residue):",
              {k: len(v) for k, v in sorted(ties.items())},
              "best four-anchor count outside both named progressions and their shifts:",
              best_other)
        if n == 70:
            print("all four-anchor tying shifts (a=residue+shift*step):",
                  {k: sorted(v) for k, v in sorted(ties.items())})
print("globally distinct (N,q,a) with square scaling removed:",
      total, "of which admit four distinct anchors:", total_four, "wins:", total_wins)
```
