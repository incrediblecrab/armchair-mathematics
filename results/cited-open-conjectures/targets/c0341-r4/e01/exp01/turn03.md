```python
from itertools import combinations, permutations
from collections import Counter
from functools import reduce
from operator import xor
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# All-k kernel search for m=4. Write L=2k+3 and x_e=2s_e.
# The odd-cycle inequalities say x belongs to L*CUT(G) (the cycle
# description of CUT for K5-minor-free graphs). All chordless cycles
# here have length <=4. Every box/cycle facet has cut-height 0 or 1,
# using half the ordinary slack for cycle facets. These heights are
# integral at (L,x) whenever the sum of x on each cycle is even.
# Thus ANY cut in a convex decomposition can be subtracted once:
# it has height 0 on tight facets and at most 1 on every other facet.
# Iteration decomposes (L,x) into L individual cuts, since subtracting
# a cut preserves even cycle sums. To lower k by one we need to
# subtract TWO copies of a cut c; these need not occur in the chosen
# decomposition. This is legal iff every height-1 side containing c
# contains at least two members of the decomposition (with multiplicity).
# The inverse coloring step appends two colors, one per side of c.
start = monotonic()
E = [(0,i) for i in range(2,6)] + [(1,i) for i in range(2,6)] + [
    (2,3),(3,4),(4,5),(2,5)]
n, N = 6, 32
U = (1<<N)-1
C = np.array([[(v>>i ^ v>>j)&1 for i,j in E]
              for v in range(0,1<<n,2)], dtype=int)
def mask(xs):
    return sum(1<<int(i) for i in xs)
def bits(b):
    while b:
        a = b & -b
        yield a.bit_length()-1
        b ^= a
sides = set()
for col in C.T:
    b = mask(np.flatnonzero(col))
    sides.update((b,U^b))
for vsz in (3,4):
    for vs in combinations(range(n),vsz):
        ix = [i for i,(u,v) in enumerate(E) if u in vs and v in vs]
        if len(ix)!=vsz or any(sum(v in E[i] for i in ix)!=2 for v in vs):
            continue
        for f in range(1<<vsz):
            if f.bit_count()%2==0: continue
            h = (np.sum(C[:,ix] != [(f>>j)&1 for j in range(vsz)],axis=1)-1)//2
            assert set(h)=={0,1}
            sides.add(mask(np.flatnonzero(h)))
sides = sorted(sides)
def primitive(S):
    blocked = 0
    for b in sides:
        if (S&b).bit_count()<=1: blocked |= b
    return blocked==U

# Primitive decompositions have no repeated cut. Their supports form
# a hereditary family invariant under vertex permutations and cut switching.
# Enumerate MAXIMAL primitive supports up to both symmetries; independently
# check the coloring of every odd sub-support of size >=7. Sizes 5 and 3
# are not needed (stop induction at k=1); size 5 was checked in turn 1,
# including all zero-edge contractions in turn 2.
perms = []
edgeperms = []
for p in permutations(range(n)):
    ep = [tuple(sorted((p[i],p[j]))) for i,j in E]
    if set(ep)!=set(E): continue
    edgeperms.append([E.index(e) for e in ep])
    row = []
    for c in range(N):
        w = sum(((c*2>>i)&1)<<p[i] for i in range(n))
        row.append((w^(63 if w&1 else 0))>>1)
    perms.append(row)
EP = np.array(edgeperms)
def images_with_zero(S):
    ix = list(bits(S))
    for p in perms:
        a = [p[i] for i in ix]
        for j in a:
            yield mask(i^j for i in a)

# Positive color certificates: masses on all branch membership patterns.
# Check every reconstructed rational solution using integer arithmetic.
mem = np.array([[(j>>i)&1 for j in range(1<<n)] for i in range(n)])
A = np.vstack([np.ones(1<<n,dtype=int),mem])
Z = np.array([mem[i]*mem[j] for i,j in E])
B = np.vstack([Z,-Z])
tested = set()
stats = Counter()
denoms = Counter()
def verify(T):
    L = T.bit_count()
    k = (L-3)//2
    v = list(bits(T))
    # Exactly one translate has XOR zero for odd L: precisely this
    # translate gives even x_e on every edge of the connected skeleton.
    shift = reduce(xor,v,0)
    x = C[[i^shift for i in v]].sum(axis=0)
    assert not np.any(x%2)
    s = x//2
    key = (k,min(map(tuple,s[EP].tolist())))
    if key in tested: return
    tested.add(key)
    rhs = np.r_[2*k+1,np.full(n,k)]
    ub = np.r_[k+1-s,s-k]
    sol = linprog(np.zeros(1<<n),A_ub=B,b_ub=ub,A_eq=A,b_eq=rhs,method="highs")
    if not sol.success:
        print("UNRESOLVED LP",k,s.tolist(),sol.message,flush=True)
        raise RuntimeError
    f = [Fraction(float(t)).limit_denominator(100000) for t in sol.x]
    d = lcm(*(t.denominator for t in f))
    z = np.array([int(t*d) for t in f],dtype=object)
    assert min(z)>=0 and np.all(A@z==rhs*d) and np.all(B@z<=ub*d)
    stats[k] += 1
    denoms[d] += 1

# SAT encodes exactly: each possible peel cut lies on a side hit <=1
# time by S. Fix 0 in S by switching. A blocking clause removes only
# subsets of a checked maximal support. A final UNSAT proves coverage.
base = CardEnc.atleast(list(range(1,N+1)),bound=7,top_id=N,
                       encoding=EncType.totalizer)
clauses = list(base.clauses)+[[1]]
w = [base.nv+1+i for i in range(len(sides))]
for j,b in enumerate(sides):
    for u,v in combinations(bits(b),2):
        clauses.append([-w[j],-1-u,-1-v])
for c in range(N):
    clauses.append([w[j] for j,b in enumerate(sides) if b>>c & 1])
mx = Counter()
done = False
print("m=4 cut sides, automorphisms",len(sides),len(perms),flush=True)
with Solver(name="g4",bootstrap_with=clauses) as sat:
    while monotonic()-start < 250:
        sat.conf_budget(30000)
        ans = sat.solve_limited()
        if ans is None: continue
        if not ans:
            done = True
            break
        S = mask(j-1 for j in sat.get_model() if 1<=j<=N)
        assert S&1 and primitive(S)
        for i in bits(U^S):
            if primitive(S|(1<<i)): S |= 1<<i
        ix = list(bits(S))
        for h in range(7,len(ix)+1,2):
            for t in combinations(ix,h): verify(mask(t))
        for M in set(images_with_zero(S)):
            sat.add_clause([i+1 for i in bits(U^M)])
        mx[len(ix)] += 1
        if sum(mx.values())%50==0:
            print("progress maximal orbits",sorted(mx.items()),
                  "exact colors",sorted(stats.items()),flush=True)
print("exhausted",done,"maximal primitive support orbits by size",sorted(mx.items()))
print("exactly colored normalized residual edge orbits by k",sorted(stats.items()),
      "certificate denominator histogram",sorted(denoms.items()),flush=True)
```
