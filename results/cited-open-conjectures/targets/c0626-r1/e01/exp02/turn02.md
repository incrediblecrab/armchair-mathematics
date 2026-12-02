```python
# For q>=8 every marker parity mask can attain length q (even mask)
# or q-1 (odd mask). Thus if d>=q-1 for any compatible mask, it wins:
# the length fits and b=0,...,d covers C_q. Otherwise every compatible
# mask has d<=q-2, so r-d>=q+2 and the length bound never binds.
#
# In the latter case keep just the parity of each binary word. Split
# markers into A (even word weight) and B (odd). Select an even number
# from A: this makes length parity compatible. Put a_j=2*c_j-1 mod 2q.
# Twice the cyclic equation is sum(a_j*x_j)+2*b-d = q mod 2q.
# We may take 2*b-d=0 for even B-count and either sign of 1 for odd.
# Compute ALL reachable subset-sum sets on C_{2q} for each class size,
# even allowing arbitrary indexed markers instead of only seven types.
from functools import lru_cache

def experiment(q):
    n = 2*q
    full = (1 << n)-1
    even = full//3
    def rot(s, k):
        return ((s << k) & full) | (s >> (n-k))
    layer = {1}
    min_A, min_B, sizes = [], [], []
    for m in range(n):
        sizes.append(len(layer))
        min_A.append(min((s & even).bit_count() for s in layer))
        min_B.append(min(((s | rot(s, 1) | rot(s, n-1)) & even).bit_count()
                         for s in layer))
        if m < n-1:
            layer = {s | rot(s, a) for s in layer for a in range(1,n,2)}
    # Both sets live on the q even residues. If their sizes sum to >q,
    # their sum contains every even residue, in particular q mod 2q.
    sums = [min_A[m]+min_B[n-1-m] for m in range(n)]
    print("q", q, "subset-sum states by layer", sizes)
    print("min |A_even|", min_A)
    print("min |B_even with odd neighbors|", min_B)
    print("worst cardinality sum", min(sums), "ambient size", q,
          "failing splits", [m for m,x in enumerate(sums) if x<=q])

    @lru_cache(None)
    def partitions(left, k, lo):
        if not k:
            return [()] if left==0 else []
        return [(v,)+tail for v in range(lo,min(q-1,left//k)+1)
                for tail in partitions(left-v,k-1,v)]
    profiles = partitions(n-1,7,1)
    checked = 0
    for mult in profiles:
        for p in range(128):
            j = p.bit_count()
            upper = n-1-sum((v^(p>>i))&1 for i,v in enumerate(mult))
            center = q-(j&1)
            assert j<=center<=upper and (center-j)%2==0
            checked += 1
    print("multiplicity profiles", len(profiles), "center checks", checked)

for q in (8,16):
    experiment(q)
```
