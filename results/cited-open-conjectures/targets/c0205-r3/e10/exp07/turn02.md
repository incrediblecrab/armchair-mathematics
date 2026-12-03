```python
from collections import Counter
from itertools import combinations, permutations
from math import comb

rows = [262,517,97,112,4192,8272,52,15,3586,3456,2944,12298,8344,5129]
old = range(14)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

# Count contact orbits independently of the separator SAT encoding.
# Six base-8 digits record (in,out) for each of the three new vertices.
# No digit can exceed 6: each new vertex has total degree 9 or 10,
# and the opposite direction contributes at least 4.
ones = sum(1 << (3*j) for j in range(6))
def fixed_count(perm, require_heavy_70):
    dp = {0: 1}
    for i,r in enumerate(rows):
        moves = []
        for pair in combinations(range(6),2):
            if tuple(sorted(2*perm[j//2]+j%2 for j in pair)) != pair:
                continue
            add_out = sum(j%2 == 0 for j in pair)
            dout = r.bit_count() + add_out
            din = sum((s>>i)&1 for s in rows) + 2-add_out
            if sorted((dout,din)) != [4,5]:
                continue
            if require_heavy_70 and ((i==7 and dout!=5) or (i==0 and din!=5)):
                continue
            moves.append(sum(1 << (3*j) for j in pair))
        nxt = Counter()
        for state,count in dp.items():
            for delta in moves:
                t = state+delta
                if not (t & (t>>1) & (t>>2) & ones):
                    nxt[t] += count
        dp = nxt
    total = 0
    for state,count in dp.items():
        d = [(state>>(3*j))&7 for j in range(6)]
        if min(d)>=4 and all(d[j]+d[j+1]>=9 for j in (0,2,4)):
            total += count
    return total

totals = []
for heavy in (False,True):
    f = [fixed_count(p,heavy) for p in [(0,1,2),(1,0,2),(1,2,0)]]
    numerator = f[0]+3*f[1]+2*f[2]
    assert numerator%6 == 0
    totals.append(numerator//6)
    print("7->0 heavy required:",heavy,"fixed counts (id,swap,cycle):",f,
          "orbits:",totals[-1],flush=True)
print("orbits witnessing 7->0 by endpoint degree alone:",totals[0]-totals[1])

# A positive control in the same family. Flip the degree types of all old
# vertices. Each has two contacts omitting one new label, in cyclic order.
SS = [sum(1<<j for j in c) for d in range(4) for c in combinations(range(17),d)]
assert len(SS)==834
ALL = (1<<17)-1
def reach(r,x,S):
    seen = todo = 1<<x
    while todo:
        b = todo & -todo
        todo ^= b
        fresh = r[b.bit_length()-1] & ~(S | seen)
        seen |= fresh
        todo |= fresh
    return seen

for shift in (1,2):
    full = rows.copy()+[0,0,0]
    for i in range(7):
        for z in range(3):
            if z != i%3: full[i] |= 1<<(14+z)
            if z != (i+shift)%3: full[14+z] |= 1<<(7+i)
    rev = [sum(1<<i for i,r in enumerate(full) if (r>>j)&1) for j in range(17)]
    degree = [(r.bit_count(),s.bit_count()) for r,s in zip(full,rev)]
    assert all(min(p)>=4 and p!=(4,4) for p in degree)
    bad = []
    for S in SS:
        x = next(bits(ALL^S))
        if reach(full,x,S) != ALL^S or reach(rev,x,S) != ALL^S:
            bad.append(S)
    missing = []
    for x,r in enumerate(full):
        for y in bits(r):
            reduced = full.copy()
            reduced[x] ^= 1<<y
            if not any(not S & ((1<<x)|(1<<y)) and not reach(reduced,x,S)&(1<<y)
                       for S in SS):
                missing.append((x,y))
    assert sum(r.bit_count() for r in full)==77
    print("cyclic omission shift:",shift,"rows:",full,"new (out,in):",degree[14:],
          "passed connectivity:",834-len(bad),
          "old arcs with a sole-crossing cut:",49-sum(max(e)<14 for e in missing),
          "all arcs with a sole-crossing cut:",77-len(missing),
          "arcs without a cut:",missing,flush=True)
```
