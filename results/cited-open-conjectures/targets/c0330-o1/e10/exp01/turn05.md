```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

# A file-independent arithmetic replay of the box already tested by direct SAT.
# Only J is constructed. No row neighborhoods or row profiles are enumerated.
@lru_cache(None)
def tau(E):
    if not E:
        return 0
    return 1 + min(tau(tuple(f for f in E if v not in f)) for v in E[0])

def avoiding(E, S):
    # Minimum size of a vertex cover disjoint from S.
    assert not any(u in S and v in S for u,v in E)
    forced = {v for f in E if any(u in S for u in f) for v in f if v not in S}
    return len(forced) + tau(tuple(f for f in E if forced.isdisjoint(f)))

def bound(J, deg, d):
    C = range(len(deg))
    h = len(J)
    p = [avoiding(J,{v}) for v in C]
    # At a root edge there are precisely two deletion slots in J.
    eligible = [tau(tuple(f for f in J if v not in f)) <= 1 for v in C]
    mandatory = {v for v in C if p[v] > 2}
    assert min(p) >= 2 and len(mandatory) <= 2

    A = [0]*len(deg)
    for e in J:
        t = avoiding(tuple(f for f in J if f != e), set(e))
        if t >= 2:
            # Keeping the root would force deletion of all d rows, leaving
            # just one column deletion. Hence at least t rows are retained.
            for v in e:
                A[v] = max(A[v], t)

    best = None
    for b in range(comb(d,2)+1):  # b = number of absent row-row edges of F
        if any(a > d or comb(a,2) > b for a in A):
            continue
        caps = []
        for v in C:
            # If j>0 rows touch v, each such row-edge witness retains at
            # least L other rows, none touching v. This gives j*L distinct
            # absent cross edges. Among the rows not touching v there are
            # separately at least C(max(A[v],L),2) absent edges.
            L = p[v]-1
            a = max(A[v],L)
            cap = min(d-deg[v], d-a, (b-comb(a,2))//L)
            caps.append(max(0,cap) if eligible[v] else 0)

        # q = number of row-column edges. Row degrees give q<=2b.
        # Each mandatory column occupies a slot in every root witness,
        # whether or not its corresponding row edge is present.
        qmax = min(2*b, 2*d,
                   sum(caps[v] for v in mandatory) +
                   min(d*(2-len(mandatory)),
                       sum(caps[v] for v in C if v not in mandatory)))
        # D=C(d+1,2)+h+q-b; reaching the threshold needs h+q-b>=d+2.
        margin = d+2 - (h+qmax-b)
        best = margin if best is None else min(best,margin)
    return best

counts = Counter()
ordered = Counter()
margins = Counter()
by_cell = {}
closest = []
for s in range(4,9):
    for d in range(1,9):
        for ab in range(2):
            for neither in range(s+1):
                for a in range(s-neither+1):
                    for b in range(min(a,s-neither-a)+1):
                        both = s-neither-a-b
                        key = (s,d,ab,neither,a,b,both)
                        J = [(0,1)] if ab else []
                        for i in range(s):
                            if neither <= i < neither+a or i >= s-both:
                                J.append((0,2+i))
                            if i >= neither+a:
                                J.append((1,2+i))
                        J = tuple(sorted(J))
                        deg = [sum(v in f for f in J) for v in range(s+2)]
                        if max(deg) == len(J):
                            why = "one-cover"
                        elif max(deg) > d:
                            why = "fixed-degree"
                        elif min(deg) == 0:
                            # A nonisolated F would attach this column to a
                            # row. Its root witness then has only one slot
                            # left for the cover-number-two graph J.
                            why = "root-witness/isolate"
                        else:
                            g = bound(J,deg,d)
                            margins[g] += 1
                            why = "no feasible b" if g is None else "edge upper bound"
                            if g is not None:
                                by_cell.setdefault((s,d),[]).append(g)
                                closest.append((g,key))
                        counts[why] += 1
                        ordered[why] += 1+(a!=b)

assert sum(counts.values()) == 4336 and sum(ordered.values()) == 7360
assert sum(margins.values()) == 459
print("Canonical exclusions:",dict(counts))
print("Ordered multiplicities:",dict(ordered))
print("Threshold minus certified edge upper bound (None = no feasible b):",
      sorted(margins.items(),key=lambda x:(x[0] is not None,x[0] or 0)))
print("Smallest finite margin by s and d=1,...,8 ('-' = no finite case):")
for s in range(4,9):
    print(s,[min(by_cell[s,d]) if (s,d) in by_cell else "-" for d in range(1,9)])
print("Any arithmetic survivor:", any(g<=0 for g,key in closest))
print("Five closest shard bounds, not hosts:", sorted(closest)[:5])
```
