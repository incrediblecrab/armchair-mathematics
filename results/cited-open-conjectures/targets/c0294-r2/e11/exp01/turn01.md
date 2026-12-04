```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from math import comb
from fractions import Fraction

w = (24, 24, 15, 8, 3, 0, 0)
q = comb(10, 3)
scores = {}
for x in combinations_with_replacement(range(11), 4):
    if sum(x) != 20:
        continue
    p = [1]
    for h in x:
        f = [comb(h, j) * comb(10-h, 3-j) for j in range(4)]
        u = [0] * (len(p)+3)
        for i, a in enumerate(p):
            for j, b in enumerate(f):
                u[i+j] += a*b
        p = u
    assert sum(p) == q**4
    scores[x] = sum(a*w[min(s, 12-s)] for s, a in enumerate(p))
M = max(scores.values())
print("profiles:", len(scores), "maximizers:", [x for x in scores if scores[x] == M],
      "M:", M, "15M:", 15*M, "24q^4:", 24*q**4)
print("mean upper bound:", Fraction(15*M, q**4),
      "selections below 24, lower bound:", q**5 - (15*q*M)//24)
assert len(scores) == 55 and scores[(5,)*4] == 329820000 and 15*M < 24*q**4

cases = tuple((a,b,c) for a,b,c in product(range(16), repeat=3)
              if a+b+c <= 15 and 15*a+8*b+3*c < 24 <= 15*a+9*b+3*c)
print("new exact triples:", cases)
assert set(cases) == {(1,1,0),(0,1,5),(0,2,2)}

# Each row (a,i,b,t) partitions a class into source side A, independent
# middle I, sink side B, and deleted T. All extant cross arcs go A -> I -> B
# and A -> B. Ordinary separators have I empty and A,B nonempty.
# A deficient Hall pair has tails I+B, forbidden heads A+I; thus |I|>|T|.
# I must be in one class, since no arc can have both ends in I.
@lru_cache(None)
def options(case, caps, budget):
    ans = []
    for low in product(*(range(v+1) for v in case)):
        h = len(caps) - sum(low)
        if h < 0:
            continue
        minima = (2,)*low[0] + (3,)*low[1] + (4,)*low[2] + (5,)*h
        if sum(minima) <= budget and all(d <= c for d,c in zip(minima,caps)):
            ans.append(low)
    return ans

def survives(rows, case):
    A,I,B,T = map(sum, zip(*rows))
    groups = []
    for side in (0,2):
        h = (A,I,B,T)[side]
        # Total possible indegree on A (outdegree on B): internal edges
        # counted once, plus every incident edge to T.
        E = comb(h,2) + h*T - sum(comb(r[side],2)+r[side]*r[3] for r in rows)
        caps = tuple(sorted(h+T-r[side]-r[3] for r in rows for _ in range(r[side])))
        groups.append(options(case, caps, E))
    caps = tuple(sorted(min(A-a,B-b)+T-t for a,i,b,t in rows for _ in range(i)))
    groups.append(options(case,caps,6*I))
    for alloc in product(*groups):
        rem = tuple(v-sum(col) for v,col in zip(case,zip(*alloc)))
        if min(rem) >= 0 and sum(rem) <= T:
            return True
    return False

ordinary = [(a,0,3-a-t,t) for a in range(4) for t in range(4-a)]
def patterns(middle):
    if not middle:
        yield from combinations_with_replacement(ordinary,5)
    else:
        for i in (1,2,3):
            for a in range(4-i):
                for t in range(4-i-a):
                    first = (a,i,3-i-a-t,t)
                    for tail in combinations_with_replacement(ordinary,4):
                        yield (first,)+tail

for hall in (False,True):
    counts = {c: Counter() for c in cases}
    samples = {c: [] for c in cases}
    for rows in patterns(hall):
        A,I,B,T = map(sum,zip(*rows))
        if T > 2 or A > B:   # global arc reversal exchanges A and B
            continue
        if (hall and I <= T) or (not hall and not A):
            continue
        for c in cases:
            if survives(rows,c):
                counts[c][T,I,A,B] += 1
                if len(samples[c]) < 3:
                    samples[c].append(rows)
    print("Hall obstruction bounds" if hall else "one-way cut bounds")
    for c in cases:
        print(c, "surviving class patterns by (|T|,|I|,|A|,|B|):",
              sorted(counts[c].items()), "examples:", samples[c])
```
