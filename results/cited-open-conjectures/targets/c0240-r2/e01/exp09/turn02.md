```python
from fractions import Fraction
from collections import Counter

# Test a stronger certificate: upper-bound admissions for u=h and
# lower-bound removals for u=1, so one comparison covers every u.
def classify(r, m, h):
    k = 3*r+3
    L = k+2
    if m-k < h+1:
        return "too few shifts avoiding any missing point"
    B = ((1 << L)-1) ^ (1 << r) ^ (1 << (2*r+2))
    mask = (1 << m)-1
    def shift(s):
        s %= m
        return ((B << s) & mask) | (B >> (m-s))
    shifts = [shift(s) for s in range(-h, h+1) if s]
    if all(sum(not (v & (1 << i)) for v in shifts) <= h
           for i in range(L) if B & (1 << i)):
        return "no outsider can qualify"
    # Relative to the canonical size, the probability of hitting s
    # given the anchor is q_s. Decreasing miss events are positively correlated.
    q = [Fraction(1, 1 << (shift(s) & ~B).bit_count()) for s in range(1, h+1)]
    lower = Fraction(1)
    for x in q:
        lower *= (1-x)**2
    # h+1 hits force at least floor(h^2/4) same-side hit pairs.
    pairs = 2*sum((h-s)*q[s-1] for s in range(1, h))
    if h >= 2 and pairs < (h*h//4)*lower:
        return "same-side pairs"
    # Read-k Holder: E[2^H] <= (2-2^-k)^(2h/k) <= 2^(2h/k).
    # At H >= h+1 the resulting upper bound, relative to the anchor,
    # is 2^(k-h-1+2h/k). Round its exponent UP, for an integer comparison.
    e = k-h-1+(2*h+k-1)//k
    if Fraction(2)**e < lower:
        return "read-k tail"
    return "needs exact trace"

all_unresolved = []
for r in range(1, 11):
    k = 3*r+3
    L = k+2
    counts = Counter()
    unresolved = []
    for h in range(r, 2*(k+10)):
        for m in range(max(L, 2*h+1), L+2*h+1):
            t = classify(r, m, h)
            counts[t] += 1
            if t == "needs exact trace":
                unresolved.append((r,m,h))
    all_unresolved.extend(unresolved)
    print("r", r, dict(counts), "unresolved h", sorted({h for _,_,h in unresolved}),
          flush=True)
print("Unresolved outside the first trace run:",
      [(r,m,h) for r,m,h in all_unresolved if r>8 or h>16])
print("Total unresolved (r,m,h):", len(all_unresolved))
```
