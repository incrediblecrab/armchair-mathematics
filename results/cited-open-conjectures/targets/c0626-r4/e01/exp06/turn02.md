```python
from itertools import product, combinations, permutations
from collections import Counter
import numpy as np

V = list(product(range(3), repeat=2))
def enc(x, y):
    return 3*(x % 3) + y % 3

# Count indexed subsequences directly for the unique surviving r=7 profile.
# The quotient basis is e0,e1,e2,e3,e5, with e4=-e3 and e6=-e5.
q_axis = (0,1,2,3,3,4,4)
q_sign = (1,1,1,1,-1,1,-1)
B = (0,0,0,1,2,3,6)
dp = np.zeros((16,) + (3,)*7, dtype=np.int64)
dp[(0,)*8] = 1
for i,b in enumerate(B):
    for sign in (1,-1):
        g = [0]*7
        g[q_axis[i]] = sign*q_sign[i]
        g[5:] = V[b]
        for _ in range(2):
            dp[1:] += np.roll(dp[:-1], shift=g, axis=tuple(range(1,8)))
unmarked = int(dp[(15,) + (0,)*7])
# For mark z, N15(S) = unmarked + dp[14,-z].
print("r=7 survivor: unmarked N15 =", unmarked)
print("r=7 all 2187 marks: N15 -> number of marks:",
      sorted(Counter(map(int,(unmarked + dp[14]).flat)).items()))

# Reduction: protect two independent a_i. If a disjoint triple of sites
# has tag sum zero, delete it. Any solution on the remainder lifts by
# choosing exactly two terms per deleted site, with ANY required difference
# mod 3. This adds six terms and zero tag, and works with or without the mark.
# At r>=13 at least 11 sites are unprotected. At r=10 exactly 8 are.
def sums0(t):
    return all(sum(V[i][j] for i in t)%3 == 0 for j in (0,1))
caps = [t for k in range(10) for t in combinations(range(9),k)
        if not any(sums0(tr) for tr in combinations(t,3))]
print("cap size histogram:", sorted(Counter(map(len,caps)).items()))
# A triple-free multiset has at most two copies of each point, and cap support.
C = (0,1,3,4)
orbit = set()
for p,q in permutations(V[1:],2):
    if (p[0]*q[1]-p[1]*q[0])%3:
        for s,t in V:
            orbit.add(tuple(sorted(enc(s+V[b][0]*p[0]+V[b][1]*q[0],
                                       t+V[b][0]*p[1]+V[b][1]*q[1]) for b in C)))
assert orbit == {c for c in caps if len(c)==4} and max(map(len,caps))==4
print("triple-free 8-site multisets: one affine orbit of size",len(orbit))

# Exceptional r=10 case: the eight unprotected tags are a doubled cap;
# the other two tags are arbitrary. Test EVERY support mask of a relation,
# even masks not needed for the particular protected columns.
local = [tuple(sorted({x+y for x,y in product(range(3),repeat=2) if (x-y)%3 == d}))
         for d in (0,1)]
shift = [[[enc(a+m*x,c+m*y) for a,c in V] for m in range(5)] for x,y in V]
def step(dp,b,d):
    nd = [0]*9
    for m in local[d]:
        for j,k in enumerate(shift[b][m]):
            nd[k] |= dp[j]<<m
    return nd

cap_sites = [b for b in C for _ in range(2)]
states = [[1]+[0]*8]
for b in cap_sites:
    states = [step(st,b,d) for st in states for d in (0,1)]
hist = Counter()
bad_examples = []
for p in range(9):
    prefix = [step(st,p,d) for st in states for d in (0,1)]
    for q in range(9):
        final = [step(st,q,d) for st in prefix for d in (0,1)]
        assert not (final[0][0]>>21)&1
        bad = [m for m in range(1,1024) if not (final[m][0]>>21)&1]
        hist[len(bad)] += 1
        if bad:
            bad_examples.append((p,q,bad[:12]))
print("r=10 doubled-cap cases: #infeasible NONZERO masks -> #ordered protected tag pairs:",
      sorted(hist.items()))
print("tested pairs x nonzero masks:",81*1023,"bad examples:",bad_examples[:5])
```
