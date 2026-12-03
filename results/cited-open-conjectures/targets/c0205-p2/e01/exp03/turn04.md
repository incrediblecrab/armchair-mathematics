```python
from itertools import combinations
from collections import Counter

# Independent necessary-condition check: no SAT, forest theorem, or bound
# on the number of degree-four vertices. The matching is not fixed.
def parameter_check(m):
    counts = Counter()
    survivors = []
    for r in range(m + 1):
        for s in range(r, m + 1):  # transpose symmetry
            p = r + s - m
            if p < 0:
                continue
            a, b = m - r, m - s
            # Hall applied to as many low rows (or low columns) as possible.
            u, v = min(a, m - 3), min(b, m - 3)
            llmin = max(0, u + 3 - s if u else 0, v + 3 - r if v else 0)
            for ll in range(llmin, min(a*b, 4*a, 4*b) + 1):
                # The two mixed blocks have sizes 4a-ll and 4b-ll.
                if 4*a-ll > a*s or 4*b-ll > r*b:
                    continue
                for h in range(max(p, 5*r-4*b+ll, 5*s-4*a+ll), r*s + 1):
                    counts["degree_Hall_parameters"] += 1
                    # For each of the h-p critical high-high edges xy take
                    # its unique-crossing rectangle A_e x B_e, |A_e|+|B_e|=m-2.
                    # At x the B_e minus their heads consume distinct nonneighbors;
                    # at y the A_e minus their tails consume distinct nonneighbors.
                    degree_sum = 2*h + 4*(a+b) - 2*ll
                    slack = m*(r+s) - degree_sum - (m-4)*(h-p)
                    if slack < 0:
                        counts["negative_slack"] += 1
                        continue
                    max_high_degree = min(m, degree_sum - 5*(r+s-1))
                    survivors.append((r,s,p,ll,h,slack,max_high_degree))
                    # An isolated high vertex consumes none of its nonneighbors,
                    # so all m-d(v) of them would be unused slack.
                    assert m-max_high_degree > slack
                    # Every vertex thus meets a high vertex on the other side:
                    # high vertices by nonisolation, low vertices since ll<4.
                    assert p == 0 and ll < 4
                    # If a high leaf x leaves no slack, B_e contains every
                    # high column. But |A_e| >= d(x)-3 >= 2, and its other
                    # row has a high neighbor, contradicting unique crossing.
                    # The column version is symmetric. Each leaf costs >=1.
                    leaves_needed = 2*(r+s-h)  # handshake, no isolates
                    assert leaves_needed > slack
                    counts["leaf_contradiction"] += 1
    print("order",m,dict(counts),
          "survivors_before_leaf_test (r,s,p,ll,h,slack,max_degree)",survivors,
          "after_leaf_test",0)

for m in (9,10,11):
    parameter_check(m)

# Independently audit the closest sampled object, using only the digraph
# definitions: for every arc deletion test every S, even after a failure.
m = 10
cols = (864,960,538,426,526,341,181,93,523,482)
P = (8,6,1,5,3,4,0,2,9,7)
assert sorted(P) == list(range(m)) and all(w >> i & 1 for w,i in zip(cols,P))
D = [sum(1 << P[j] for j,w in enumerate(cols) if w >> i & 1 and P[j] != i)
     for i in range(m)]
z = (1 << m) - 1
sets = [z ^ sum(1 << i for i in S)
        for k in range(3) for S in combinations(range(m),k)]
def sc(G,L):
    for i in range(m):
        if not (L >> i & 1):
            continue
        seen = todo = 1 << i
        while todo:
            b = todo & -todo
            new = G[b.bit_length()-1] & L & ~seen
            todo = (todo ^ b) | new
            seen |= new
        if seen != L:
            return False
    return True
assert all(sc(D,L) for L in sets)
counts, surplus = Counter(), []
for i,w in enumerate(D):
    for j in range(m):
        if w >> j & 1:
            G = D.copy()
            G[i] ^= 1 << j
            failures = sum(not sc(G,L) for L in sets)
            counts[failures] += 1
            if not failures:
                surplus.append((i,j))
print("closest D outmasks",D,"degree pairs(out,in)",
      sorted(Counter((w.bit_count(),sum(q>>i&1 for q in D))
                     for i,w in enumerate(D)).items()),
      "intact strong",len(sets),"of",len(sets),
      "arc histogram (#failing_S, #arcs)",sorted(counts.items()),
      "noncritical",surplus)
```
