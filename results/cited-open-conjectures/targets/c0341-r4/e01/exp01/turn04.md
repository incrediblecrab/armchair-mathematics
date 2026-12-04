```python
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
m,n,N = 5,7,64
# Vertices 0,...,4 on the rim, 5 and 6 hubs. Fix bit 6 of each cut to 0.
E = [(h,i) for h in (5,6) for i in range(5)] + [(i,(i+1)%5) for i in range(5)]
C = np.array([[(v>>i ^ v>>j)&1 for i,j in E] for v in range(N)],dtype=int)
U = (1<<N)-1
def mask(g):
    return sum(1<<int(i) for i in g)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def perm(v,p):
    x = sum(((v>>i)&1)<<p[i] for i in range(n))
    return x^127 if x>>6 else x
group = []
edges = list(map(frozenset,E))
for r in range(5):
    for sign in (-1,1):
        for swap in (0,1):
            p = [(r+sign*i)%5 for i in range(5)] + [5+swap,6-swap]
            group.append(([perm(i,p) for i in range(N)],
                          [edges.index(frozenset((p[i],p[j]))) for i,j in E]))
EP = np.array([a for _,a in group])
# A 3-dimensional subspace on three consecutive rim bits has index 8.
# Every support of size >=9 has a pair with a difference in this subspace.
anchor = []
for j in range(1,8):
    O = {a[j] for a,_ in group}
    if O not in anchor: anchor.append(O)
print("anchor types",[(min(o),len(o)) for o in anchor],flush=True)

# Facet heights of cuts; h(F,c)=(|F xor c_cycle|-1)/2.
H = [h for col in C.T for h in (col,1-col)]
for b in range(3,6):
    for vs in combinations(range(n),b):
        ix = [i for i,(u,v) in enumerate(E) if u in vs and v in vs]
        if len(ix)!=b or any(sum(v in E[i] for i in ix)!=2 for v in vs):
            continue
        for F in range(1,1<<b):
            if F.bit_count()%2:
                H.append((np.sum(C[:,ix] != [(F>>j)&1 for j in range(b)],axis=1)-1)//2)
H = np.array(H)
sides = [(mask(np.flatnonzero(h>=1)),mask(np.flatnonzero(h==2))) for h in H]
def primitive(S):
    blocked = 0
    for b,a in sides:
        ht = (b&S).bit_count()+(a&S).bit_count()
        if ht<=1: blocked |= b
        elif ht<=3: blocked |= a
    return blocked==U
print("facet types by maximum cut height",dict(Counter(map(int,H.max(axis=1)))),flush=True)

# Extension of cut decomposition to C5: if a height-2 cut with rim
# mask a is unsafe for ONE-copy subtraction, slack <=1 and mass >= L-1
# lies on distance-4 neighbours of a (strictly >L-1 if a has mass).
# Those neighbours form an independent set in the far-mask graph.
# For L>=2 not every positive-mass mask can be unsafe: two adjacent
# unsafe positive masks would require disjoint masses each >L-1.
# Width-one facets allow any positive-mass cut. Therefore an integral
# cycle-even point in L*CUT decomposes integrally also for this skeleton.

# Encode an obstruction to peeling TWO identical cuts: for each possible
# peel c require some facet with sum_S h < 2h(c). Repeated cuts are
# automatically peelable, so all primitive supports are subsets.
clauses = [[1]]
top = N
witness = [[] for _ in range(N)]
for h in H:
    ids = [i+1 for i in range(N) if h[i]]
    twice = [i+1 for i in range(N) if h[i]==2]
    for cut_height, lim in [(1,1)]+([(2,3)] if twice else []):
        top += 1
        w = top
        if not twice:
            clauses.extend([-w,-x,-y] for x,y in combinations(ids,2))
        else:
            enc = CardEnc.atmost(ids+twice,bound=lim,top_id=top,encoding=EncType.seqcounter)
            top = enc.nv
            clauses.extend([-w,*c] for c in enc.clauses)
        for i in range(N):
            if h[i]>=cut_height: witness[i].append(w)
clauses += witness
# Select the earliest represented pair orbit, translating one such
# pair to 0 and its orbit representative. Earlier differences are absent.
choices = list(range(top+1,top+1+len(anchor)))
top += len(anchor)
clauses.append(choices)
for j,(o,t) in enumerate(zip(anchor,choices)):
    clauses.append([-t,min(o)+1])
    for earlier in anchor[:j]:
        for d in earlier:
            clauses.extend([-t,-(u+1),-((u^d)+1)] for u in range(N) if u<(u^d))

mem = np.array([[(j>>i)&1 for j in range(1<<n)] for i in range(n)])
A = np.vstack([np.ones(1<<n,dtype=int),mem])
Z = np.array([mem[i]*mem[j] for i,j in E])
B = np.vstack([Z,-Z])
tested,denoms = set(),Counter()
def color(v):
    L = len(v)
    shift = reduce(xor,v,0)
    x = C[[i^shift for i in v]].sum(axis=0)
    assert not np.any(x%2)
    k,s = (L-3)//2,x//2
    key = (k,min(map(tuple,s[EP].tolist())))
    if key in tested: return
    rhs = np.r_[2*k+1,np.full(n,k)]
    ub = np.r_[k+1-s,s-k]
    sol = linprog(np.zeros(1<<n),A_ub=B,b_ub=ub,A_eq=A,b_eq=rhs,method="highs")
    if not sol.success:
        print("candidate k,s,E",k,s.tolist(),E,sol.message,flush=True)
        raise RuntimeError("Requires exact infeasibility certificate")
    f = [Fraction(float(t)).limit_denominator(100000) for t in sol.x]
    d = lcm(*(t.denominator for t in f))
    z = np.array([int(t*d) for t in f],dtype=object)
    assert min(z)>=0 and np.all(A@z==rhs*d) and np.all(B@z<=ub*d)
    tested.add(key)
    denoms[k,d]+=1

blocks = []
mx = Counter()
for bound in (15,13,11,9):
    if monotonic()-start>244: break
    enc = CardEnc.atleast(list(range(1,N+1)),bound=bound,top_id=top,encoding=EncType.totalizer)
    done = False
    print("starting primitive support threshold",bound,flush=True)
    with Solver(name="g4",bootstrap_with=clauses+enc.clauses+blocks) as sat:
        while monotonic()-start<246:
            sat.conf_budget(16000)
            ans = sat.solve_limited()
            if ans is None: continue
            if not ans:
                done = True
                break
            S = mask(j-1 for j in sat.get_model() if 1<=j<=N)
            assert S.bit_count()>=bound and primitive(S)
            for i in bits(U^S):
                if primitive(S|(1<<i)): S |= 1<<i
            v = list(bits(S))
            for h in range(9,len(v)+1,2):
                for t in combinations(v,h): color(t)
            mx[len(v)]+=1
            images = set()
            for a,_ in group:
                ix = [a[i] for i in v]
                for b in ix:
                    M = mask(i^b for i in ix)
                    if any(M>>min(o)&1 for o in anchor):
                        images.add(M)
            for M in images:
                block = [i+1 for i in bits(U^M)]
                blocks.append(block)
                sat.add_clause(block)
            if sum(mx.values())%50==0:
                print("progress maximal orbits",sorted(mx.items()),"certified",len(tested),flush=True)
    print("threshold,exhausted,orbits,exact positive certificates",
          bound,done,sorted(mx.items()),sorted(Counter(k for k,_ in tested).items()),flush=True)
    if not done: break
print("certificate denominators by (k,denominator)",sorted(denoms.items()),flush=True)
```
