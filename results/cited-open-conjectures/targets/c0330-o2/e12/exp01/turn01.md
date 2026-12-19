```python
from itertools import combinations, permutations
from collections import Counter
from math import comb

P = tuple(range(6))
Emin, r, Dmax = 106, 10, 12

# An edge repaired outside I does not change any incidence at I.
# Try every placement of the surviving I-vertices in the six path slots.
for j in (5, 6):
    I = tuple(range(r-j))
    slack = (j-6)**2
    tried, passed = Counter(), Counter()
    for ne in range(slack+1):
        for edges in combinations(combinations(I, 2), ne):
            for nd in range(slack-ne+1):
                for deficient in combinations(I, nd):  # slack <= 1
                    for t in range(1, len(I)+1):
                        u = len(I)-t
                        for kept in combinations(I, t):
                            need = {
                                i: Dmax - (i in deficient)
                                   - sum(i in e for e in edges) - (r-u)
                                for i in kept
                            }
                            assert min(need.values()) > 0  # all kept vertices active
                            for pos in permutations(P, t):
                                tried[u] += 1
                                f = dict(zip(kept, pos))
                                if any(a in f and b in f and abs(f[a]-f[b]) == 1
                                       for a, b in edges):
                                    continue
                                if all(sum(x not in pos and abs(x-f[i]) > 1 for x in P)
                                       >= need[i] for i in kept):
                                    passed[u] += 1
    m1 = 16-len(I)
    lower = Emin-Dmax*len(I)
    upper = comb(m1, 2) - (m1-m1//10)  # established smaller slice in log
    print("j =", j, "placements (u, tried, passed):",
          [(u, tried[u], passed[u]) for u in sorted(tried)],
          "after deleting I: m, lower, upper =", (m1, lower, upper))

# Mark an edge whose original cross row and column are full. All surviving
# nonendpoints see the opposing marked endpoint. A marked endpoint is active
# unless its opposite block is a singleton. Its degree also bounds p,q by 5.
def profiles(j):
    for p in range(1, 6):
        for q in range(p, 6):
            for u in range(r-j+1):
                c = p+q-(2*j-r)-u
                if 0 <= c <= r-u:
                    yield p, q, u, c

def distances(j, z):
    p, q, u, c = z
    return (j-p+c, j-q+c)

def block_active(z):
    p, q, u, c = z
    return p+q-int(p == 1)-int(q == 1)

# At j=7 every common survivor has degree >=11 before the ten omissions.
left7 = [z for z in profiles(7) if block_active(z)+3-z[2] <= 6]
print("j = 7: profiles before activity test:", len(list(profiles(7))))
print("after activity test (profile, anchor distances):",
      [(z, distances(7, z)) for z in left7])
print("after excluding 5,6:",
      [z for z in left7 if not {5, 6}.intersection(distances(7, z))])

left8 = [z for z in profiles(8) if not {5, 6}.intersection(distances(8, z))]
print("j = 8 after excluding only 5,6:",
      [(z, distances(8, z), block_active(z)) for z in left8])
print("after block activity test (profile, required I-isolates):",
      [(z, max(0, block_active(z)+2-z[2]-6)) for z in left8 if block_active(z) <= 6])
print("after block activity and also excluding 7:",
      [z for z in left8 if block_active(z) <= 6 and 7 not in distances(8, z)])

# Independent check of the proposed j=8,c=0 edge choice, without using the
# j=7 exclusion. An eligible isolate must have all its neighbors in A+B
# and degree d<=10. Count clean cross edges meeting every eligible neighborhood.
for d in range(8, 11):
    minimum = 64
    for h in range(d-8+1):  # holes + (12-d) <= 4
        shapes = {(len({x//8 for x in H}), len({x%8 for x in H}))
                  for H in combinations(range(64), h)}
        for dirtyA, dirtyB in shapes:
            a, b = 8-dirtyA, 8-dirtyB
            for nA in range(d-8, 9):
                nB = d-nA
                x, y = max(0, nA-dirtyA), max(0, nB-dirtyB)
                minimum = min(minimum, a*b-(a-x)*(b-y))
    print("one eligible vertex: degree, minimum clean edges hitting it =", (d, minimum))

# Two eligible vertices spend the entire budget: degrees 10, no holes.
minimum = 64
for a in range(2, 9):
    for b in range(2, 9):
        x, y = 10-a, 10-b
        for i in range(max(0, a+b-8), min(a, b)+1):
            for k in range(max(0, x+y-8), min(x, y)+1):
                hits = (64-(8-a)*(8-x)-(8-b)*(8-y)
                        +(8-a-b+i)*(8-x-y+k))
                minimum = min(minimum, hits)
print("two eligible vertices: minimum clean edges hitting both =", minimum)
```
