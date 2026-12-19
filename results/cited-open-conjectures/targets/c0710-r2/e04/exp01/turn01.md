```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from collections import Counter

# Seed: 2-isogeny descent on E=[0,10,0,9,0] and E'=[0,-20,0,64,0].
# On E the possible squareclasses are ±1, ±3; x=1 (identity class),
# -1, 3, -3 represent them, with the identity class supplied by infinity.
# On E' negative x is impossible. Test its only nontrivial candidate, 2.
M = 128
sq = {z*z % M for z in range(M)}
obstructions = [(u,v) for u in range(M) for v in range(M)
                if (u | v) & 1 and
                (2*u**4 - 20*u*u*v*v + 32*v**4) % M in sq]
assert not obstructions
seed = lambda x: x*(x+1)*(x+9)
assert [seed(x) for x in (-9,-3,-1,0,3)] == [0,36,0,0,144]
reductions = {p: 1 + sum((y*y-seed(x)) % p == 0
                          for x in range(p) for y in range(p))
              for p in (5,7,11,13,17,19)}
print("seed: primitive residue pairs for dual class 2 mod 128:", len(obstructions))
print("seed: descent image sizes 4,1; 2^rank = 4*1/4; good reductions:", reductions)

# Necessary screen for a forbidden quadruple, not a rank-zero oracle.
# P=(0,bcd) is rational. Mazur plus full rational 2-torsion implies
# that if P is torsion its order must be 3, 4, 6, or 8.
def inspect(b,c,d):
    e,f,g = -b*c,-b*d,-c*d
    a2 = -(e+f+g)
    a4 = e*f+f*g+g*e
    P = (F(0),F(b*c*d))
    def add(U,V):
        if U is None: return V
        if V is None: return U
        x,y = U
        z,w = V
        if x == z and y == -w: return None
        m = ((3*x*x+2*a2*x+a4)/(2*y) if x == z else (w-y)/(z-x))
        t = m*m-a2-x-z
        return t,m*(x-t)-y
    D = add(P,P)
    if D[1] == 0:
        n = 4
    else:
        H = add(D,D)
        if H[0] == D[0]:
            n = 3 if D[0] == 0 else 6
        elif H[1] == 0:
            n = 8
        else:
            return 0,False
    U = None
    for _ in range(n):
        for T in (None,(e,0),(f,0),(g,0)):
            W = add(U,T)
            if W is not None and W[0] > 0: return n,False
        U = add(U,P)
    assert U is None
    return n,True

counts = Counter()
possible = set()
for b,c,d in combinations(range(1,57),3):
    if gcd(gcd(b,c),d) != 1: continue
    n,keep = inspect(b,c,d)
    counts[n,keep] += 1
    if keep: possible.add((b,c,d))
print("primitive oriented types by (order of P, passes necessary screen), 0=infinite:",
      sorted(counts.items()))
print("screen survivors not of the shape d=b+c:",
      sorted(t for t in possible if t[2] != t[0]+t[1]))
S = (0,1,3,9,14,22,27,34,42,47,53,55,56)
def norm(i,j,k,l):
    h = gcd(gcd(j-i,k-i),l-i)
    return ((j-i)//h,(k-i)//h,(l-i)//h)
hits = Counter(norm(*s) for s in combinations(S,4) if norm(*s) in possible)
print("given support: seed occurrences",
      [s for s in combinations(S,4) if norm(*s)==(1,3,4)])
print("given support: all types still eligible as obstructions:", sorted(hits.items()))
```
