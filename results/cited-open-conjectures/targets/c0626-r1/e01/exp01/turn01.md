```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import comb

def dot(a, v):
    return sum(x*y for x, y in zip(a, v)) % 3

# Restrict relation parameters to any 3-space orthogonal to sum(v_i).
# The projected columns span F_3^3, and every row weight W is divisible by 3.
# Seek a nonzero row with no 2 on B and 8-b <= W <= D = 2s-7.
# Such a row works for EVERY placement of P: all |P| extra triples are available.
V = list(product(range(3), repeat=3))
E = [(1,0,0), (0,1,0), (0,0,1)]

# b=5: every nonzero eligible row has W>=3 and W<=2s-5=D+2,
# hence W<=D. Normalize a basis of B; enumerate the remaining multiset.
for rank in range(4):
    types = [v for v in V if not any(v[rank:])]
    hist = Counter()
    for tail in combinations_with_replacement(types, 5-rank):
        B = E[:rank] + list(tail)
        eligible = sum(all(dot(a,v) != 2 for v in B) for a in V[1:])
        hist[eligible] += 1
    print("b=5 rank", rank, "normalized cases", sum(hist.values()),
          "eligible nonzero row count -> cases", dict(sorted(hist.items())))
    assert min(hist) > 0

# b=2: on ann(B), a row above D has W>=D+3=2s-4, so all s-2
# ordinary residues are 2. Its negative then hits at W=s-2.
# Thus failure forces W(a)=W(-a)=3 for each nonzero a in ann(B),
# and exactly two columns are nonzero on each such projective direction.
# If rank(B)<=1, test that demand on a 2-space in ann(B).
lines = [(1,0),(0,1),(1,1),(1,2)]
patterns = {tuple(int(dot(a,v) != 0) for a in lines)
            for v in product(range(3), repeat=2)}
reachable = {(0,0,0,0)}
while True:
    nxt = reachable | {tuple(x+y for x,y in zip(u,p))
                       for u in reachable for p in patterns
                       if all(x+y <= 2 for x,y in zip(u,p))}
    if nxt == reachable:
        break
    reachable = nxt
print("b=2 rank<=1: incidence patterns", sorted(patterns),
      "reachable capped totals", len(reachable),
      "target (2,2,2,2) reachable", (2,2,2,2) in reachable)
assert (2,2,2,2) not in reachable

# rank(B)=2: normalize B=e1,e2. Along e3 the only two nonzero
# residues are 1 and 2. Normalize those columns to e3 and (u,v,2).
# The other s-4 columns lie in z=0. Let H be their ordinary integer
# weight on one coordinate axis, and j the matching coordinate of (u,v,2).
# Row (axis,0) has weight 1+H+j <= 1+2(s-4)+2 = D+2.
# Failure forces this multiple of 3 to equal 3, so H<=2.
# All three (axis,z) weights are then <=7<D, so all must equal 3.
axis_cases = []
for H,j in product(range(3), repeat=2):
    weights = tuple(1+H+z+(j-z)%3 for z in range(3))
    if weights == (3,3,3):
        axis_cases.append((H,j))
print("b=2 rank=2: surviving (H,j) on each axis", axis_cases)
assert axis_cases == [(0,2)]

# Both planar weights vanish: all s-4 planar columns are zero.
core = E + [(2,2,2)]
witness = (1,1,2)
residues = tuple(dot(witness,v) for v in core)
print("remaining core", core, "witness", witness, "residues", residues,
      "W", sum(residues), "length after adding all |P|=k-2 triples: 3k")
assert residues == (1,1,2,2)

# Direct indexed count from the definitions for a lift of that last case,
# t=2, B={1,2}, P={3,4,5}. The fifth column provides the fourth dimension.
cols = [v+(0,) for v in core] + [(0,0,0,1)] + [(0,0,0,0)]*6
mult = [1,1,5,5,5] + [2]*6
D = 15
N = hitting_rows = 0
for a in product(range(3), repeat=4):
    dp = [1] + [0]*D
    for v,m in zip(cols,mult):
        nd = [0]*(D+1)
        for h in range(dot(a,v), m+1, 3):
            for i in range(D+1-h):
                nd[i+h] += dp[i]*comb(m,h)
        dp = nd
    N += dp[D]
    hitting_rows += int(dp[D] != 0)
print("explicit lift: rank(G)=7, sequence length", sum(mult),
      "hitting rows out of 81", hitting_rows, "indexed N_15", N)
```
