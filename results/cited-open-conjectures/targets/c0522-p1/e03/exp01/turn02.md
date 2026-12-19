```python
from collections import Counter
from itertools import combinations
import numpy as np

A, B = tuple(range(3)), tuple(range(3, 6))
P, Q = tuple(range(6, 10)), tuple(range(10, 14))
L, R = tuple(range(14, 17)), tuple(range(17, 20))
V = set(range(20))
fixed_H = {tuple(sorted((u, v)))
           for U, W in ((A, P + L), (B, Q + R), (P, Q))
           for u in U for v in W}
bit = {e: 1 << i for i, e in enumerate(combinations(L + R, 2))}
masks = np.arange(1 << 15, dtype=np.int32)
for u in L + R:
    star = sum(b for e, b in bit.items() if u in e)
    masks = masks[(masks & star) != star]
assert len(masks) == 27449

# Independent labeled check: enumerate the 9!! pairings of a ten-set.
# For each pairing avoiding fixed H-edges, record the free edges it needs in G.
def matching_counts(vertices):
    patterns = Counter()
    def visit(s, used):
        if not s:
            patterns[used] += 1
            return
        for j in range(1, len(s)):
            e = (s[0], s[j])
            if e not in fixed_H:
                visit(s[1:j] + s[j+1:], used | bit.get(e, 0))
    visit(tuple(sorted(vertices)), 0)
    counts = np.zeros(len(masks), dtype=np.int32)
    for needed, multiplicity in patterns.items():
        counts += multiplicity * ((masks & needed) == 0)
    return counts

S_P = set(P[:3] + A + Q)
S_Q = set(Q[:3] + B + P)
assert not matching_counts(S_P).any() and not matching_counts(S_Q).any()
x = matching_counts(V - S_P)
y = matching_counts(V - S_Q)
print("exterior matchability (P witness, Q witness) -> labeled completions:",
      {(a, b): int(((x.astype(bool) == a) & (y.astype(bool) == b)).sum())
       for a in (False, True) for b in (False, True)})
best = np.maximum(x, y)
i = int(best.argmin())
print("minimum over completions of max(p(V-S_P),p(V-S_Q)):",
      int(best[i]))
print("attaining free H mask, free G-edges, exterior matching counts:",
      int(masks[i]), [e for e, b in bit.items() if not (int(masks[i]) & b)],
      int(x[i]), int(y[i]))
print("completions at the minimum:", int((best == best[i]).sum()))
```
