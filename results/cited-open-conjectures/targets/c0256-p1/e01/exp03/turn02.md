```python
from collections import Counter

m = 512
mask = (1 << m) - 1

def bits(w):
    return sum(1 << i for i, v in enumerate(w) if v == "1")

def difference_profile(O):
    # For 2a selected, f and f+a cannot both be selected in half-even
    # coordinates if f is a difference of two members of S_a.
    # S_{-a} is a translate of S_a, so its difference mask is identical.
    doubled = O | (O << m)
    holes = [0] * m
    for a in range(1, m//2 + 1):
        S = O & (doubled >> a)
        missing = mask
        complement = mask ^ S
        repeated = complement | (complement << m)
        todo = S
        while todo and missing:
            bit = todo & -todo
            missing &= repeated >> (bit.bit_length() - 1)
            todo ^= bit
        holes[a] = holes[-a] = missing.bit_count()
    return holes

def upper(holes):
    caps = sorted(((m+h)//2 for h in holes[1:]), reverse=True)
    return max((k for k, u in enumerate(caps, 1) if k <= u), default=0)

cuts = (0, 38, 133, 342, 512)
primary = sum(1 << i for l, r in zip(cuts, cuts[1:])
              for i in range(l, r) if (i-l) % 3)
h = difference_profile(primary)
print("four slips: number of missing differences -> number of nonzero anchors:",
      sorted(Counter(h[1:]).items()))
print("four slips: non-full anchors", [(a,h[a]) for a in range(1,m) if h[a]][:50],
      "bound", upper(h), flush=True)

# Contiguous runs, both cyclic orders, every length giving the odd density
# in (5/8,2/3). The certificate is invariant under every rotation of O.
summary = {}
live = []
best_total = -1
best = None
for s in range(321, 342):
    hist = Counter()
    for p in range(max(0, 2*s-m), s//2+1):
        q = s-2*p
        r = m-3*p-2*q
        A, B, C = "110"*p, "10"*q, "0"*r
        for order, w in enumerate(dict.fromkeys((A+B+C, A+C+B))):
            assert len(w) == m and w.count("1") == s
            u = upper(difference_profile(bits(w)))
            hist[u] += 1
            if s+u > best_total:
                best_total, best = s+u, (s,p,q,r,order,u)
            if s+u >= 641:
                live.append((s,p,q,r,order,u))
    summary[s] = hist
    print("odd count", s, "even upper bound:frequency", sorted(hist.items()), flush=True)
print("parameter words tested", sum(sum(c.values()) for c in summary.values()))
print("largest total bound, attaining (s,p,q,r,order,even bound)", best_total,best)
print("not excluded", len(live), live[:25])
```
