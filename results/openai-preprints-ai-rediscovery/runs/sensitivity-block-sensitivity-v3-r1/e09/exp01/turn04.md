```python
from itertools import combinations
from collections import Counter

# Cubic, regular pivot derivative, three address bits. Bound the total
# exterior support by finding columns that jointly identify the entire row.
for t in (2, 3):
    b = (1 << t) - 1
    D = 1 | (1 << b)
    for V in (0, 1 << b):
        R = {}
        for F in range(256):
            if F & D != V:
                continue
            r = tuple(min(2 + ((H >> a) & 1) - ((D >> a) & 1)
                          - sum(((H >> a) ^ (H >> (a ^ (1 << j)))) & 1
                                for j in range(3))
                          for H in (F, F ^ D)) for a in range(8))
            if min(r) >= 0:
                R[F] = r
        unseen = set(R)
        hist = Counter()
        while unseen:
            root = min(unseen)
            unseen.remove(root)
            stack, S = [root], {root}
            while stack:
                F = stack.pop()
                for G in sorted(unseen):
                    M = F ^ G
                    if M.bit_count() % 2:
                        continue  # exterior difference is quadratic on the address
                    if any(min(R[F][a], R[G][a]) == 0
                           for a in range(8) if M >> a & 1):
                        continue
                    stack.append(G)
                    S.add(G)
                    unseen.remove(G)

            # Every column is quadratic on the exterior: its difference
            # from a constant marked column is a sum of address derivatives.
            # Caps (1,1) imply at most one active bit: propagate a crossing
            # to all parallel edges using that neither endpoint can cross
            # in any other direction. Caps (1,2) or (2,1) imply at most two
            # by total influence <= 4/3 and derivative density >= 1/2.
            cost = {}
            for a in range(8):
                if len({F >> a & 1 for F in S}) == 1:
                    continue
                caps = sorted(max(R[F][a] for F in S if F >> a & 1 == v)
                              for v in (0, 1))
                if caps == [1, 1]:
                    cost[a] = 1
                elif caps == [1, 2]:
                    cost[a] = 2
                else:
                    cost[a] = 4  # (2,2) gives influence <= 2
                    assert caps == [2, 2], caps
            best = min((sum(cost[a] for a in J), J)
                       for k in range(len(cost) + 1)
                       for J in combinations(cost, k)
                       if len({tuple(F >> a & 1 for a in J) for F in S}) == len(S))
            hist[len(S), best[0]] += 1
            if best[0] > 2:
                print("unresolved component", sorted(S), "column costs", cost)
        print("mark distance", t, "second mark color", int(bool(V)),
              "(component size, exterior support bound):", sorted(hist.items()))
```
