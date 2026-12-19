```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import random
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver

# Search for a set that defeats the four-index hypothesis. Only the five
# rank-zero, torsion-order-eight patterns of Proposition 5 are hard exclusions.
hard = {(1,2,3), (1,3,4), (1,4,5), (2,3,5), (1,5,6)}
def pattern(i,j,k,l):
    a,b,c = j-i,k-i,l-i
    d = gcd(gcd(a,b),c)
    a,b,c = a//d,b//d,c//d
    return min((a,b,c),(c-b,c-a,c))

# For hits at 0,a,b,c put h=q/(initial term), x=ab+abc*h.
# The product of the three normalized square terms gives a point on
# y²=x(x+A)(x+B), A=a(c-b), B=b(c-a). The constant point is (ab,abc).
def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y = P
    u,v = Q
    if x == u:
        if y == -v: return None
        m = (3*x*x+2*(A+B)*x+A*B)/(2*y)
    else:
        m = (v-y)/(u-x)
    w = m*m-A-B-x-u
    return w, m*(x-w)-y

def infinite(P,A,B):
    # Full rational two-torsion: Mazur implies every torsion order divides 6 or 8.
    D = add(P,P,A,B)
    if D is None: return False
    T = add(D,P,A,B)
    if T is None or T[1] == 0: return False
    U = add(D,D,A,B)
    return U is not None and U[1] != 0

@lru_cache(None)
def generator(p):
    if p in hard: return None
    a,b,c = p
    A,B = a*(c-b),b*(c-a)
    P = (F(a*b),F(a*b*c))
    if infinite(P,A,B): return P
    for d in (1,2,3,4):
        e = d*d
        for lo,hi in ((1,5001),(-B*e+1,-A*e)):
            for n in range(lo,hi):
                v = n*(n+A*e)*(n+B*e)
                r = isqrt(v)
                if r*r != v or gcd(n,d) != 1: continue
                R = F(n,e), F(r,d**3)
                if infinite(R,A,B): return R
    return None

V = tuple(range(57))
# costs are search scores, not SAT clauses or assertions about unknown ranks.
cost = np.zeros((57,57,57,57),dtype=np.int16)
cnf = [[1]] + CardEnc.equals(lits=list(range(1,58)),bound=13).clauses
seen, positive, hardcopies = set(), set(), 0
for I in combinations(V,4):
    p = pattern(*I)
    seen.add(p)
    if p in hard:
        hardcopies += 1
        cnf.append([-i-1 for i in I])
        w = 1000
    elif generator(p) is not None:
        positive.add(p)
        continue
    else:
        w = 1
    for s in range(4):
        cost[I[:s]+I[s+1:]+(I[s],)] = w
print("normalized patterns / certified positive rank / Prop.5 copies:",
      len(seen),len(positive),hardcopies,flush=True)

with Solver(name="g3",bootstrap_with=cnf) as sat:
    assert sat.solve()
    seed = tuple(sorted(x-1 for x in sat.get_model() if 1 <= x <= 57))
assert len(seed)==13 and seed[0]==0

def score(S):
    return sum(int(cost[I]) for I in combinations(sorted(S),4))

benchmark = tuple(n for n in V if isqrt(1+24*n)**2==1+24*n)
extensions = [tuple(sorted(benchmark+(n,))) for n in V if n not in benchmark]
legal = [S for S in extensions if score(S)<1000]
starts = [seed]+legal
best = min(starts,key=score)
bestval = score(best)
print("SAT seed:",seed,"benchmark:",benchmark,
      "hard-legal one-index extensions:",len(legal),
      "initial best unresolved quartets:",bestval,flush=True)

rng = random.Random(570013)
tri = np.array(list(combinations(range(12),3))).T
for restart in range(100):
    if bestval == 0: break
    S = list(best if restart%2==0 else rng.choice(starts))
    for step in range(350):
        j = rng.randrange(1,13)
        base = np.array(S[:j]+S[j+1:])
        x,y,z = base[tri]
        penalty = cost[x,y,z].sum(axis=0)
        remaining = int(penalty[base].sum())//4
        penalty[base] = 1000000
        low = int(penalty.min())
        assert low<1000
        if rng.random()<0.12:
            limit = min(999,low+rng.choice((1,2,4,10)))
        else:
            limit = low
        v = int(rng.choice(np.flatnonzero(penalty<=limit)))
        S = sorted([*map(int,base),v])
        val = remaining+int(penalty[v])
        if val<bestval:
            best,bestval = tuple(S),val
            if val==0: break

assert bestval == score(best)
unknown = [(I,pattern(*I)) for I in combinations(best,4) if cost[I]]
print("best set:",best,"certified positive-rank quartets:",715-len(unknown),
      "of 715; unresolved:",unknown)
print("This is an index-set search, not a simultaneous square progression.")
```
