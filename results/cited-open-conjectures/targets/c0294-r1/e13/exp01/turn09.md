```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = monotonic()
W = (0, 1, 2, 3, 6, 9, 12, 15, 18, 21, 50)
h = tuple(F(z, 60) for z in (1, 0, 0, 2, 0, 0, 0, 0, 0, 26))
def row(xs):
    return tuple(sum(max(abs(x)-j, 0) for x in xs) for j in range(10))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
assert all(dot(row([x]), h) == F(W[abs(x)],60) for x in range(-10,11))

edges = [(u,v) for u,v in combinations(range(25),2) if u//5 != v//5]
regular = [(u,v) if v//5-u//5 <= 2 else (v,u) for u,v in edges]
assert Counter(u for u,v in regular) == Counter({u:10 for u in range(25)})

def hall_row(types):
    # Begin with a feasible orientation. Sending a unit down a free arc
    # reverses it. Flow from vertex u to terminal 25 is its final outdegree.
    G = nx.MultiDiGraph()
    free = []
    initial = [0]*25
    for u,v in regular:
        a,b = types[u],types[v]
        if a != b and a != 3 and b != 3:
            initial[u if a>b else v] += 1
        else:
            free.append((u,v))
            G.add_edge(u,v,key=0,capacity=1,weight=0)
            initial[u] += 1
    for u,d in enumerate(initial):
        G.add_node(u,demand=-d)
        for k in range(1,21):
            G.add_edge(u,25,key=k,capacity=1,weight=2*k-1)
    G.add_node(25,demand=250)
    val,flow = nx.network_simplex(G)
    d = initial[:]
    reach = [0]*25
    for u,v in free:
        z = flow[u][v][0]
        assert z in (0,1)
        if z:
            d[u] -= 1
            d[v] += 1
            u,v = v,u
        reach[u] |= 1<<v
    assert val == sum(t*t for t in d)
    assert d == [sum(flow[u][25].values()) for u in range(25)]
    for v in range(25):
        bit = 1<<v
        for u in range(25):
            if reach[u]&bit:
                reach[u] |= reach[v]
    # Exact residual optimality certificate, simultaneously for EVERY convex
    # cost: reversing a free path transfers one unit from its start to its end.
    assert all(not (reach[u]>>v&1) or d[u]<=d[v]+1
               for u in range(25) for v in range(25))
    return row([x-10 for x in d])

rows = {}
def submit(r,tag):
    rows.setdefault(r,tag)

pairs = [(r,p) for r in range(5) for p in range(6-r)]
four = list(combinations_with_replacement(pairs,4))
counts = Counter()
mins = {}
for s in range(1,6):
    for A in four:
        r0 = s-1-sum(r for r,p in A)
        if not 0<=r0<=5-s:
            continue
        rev = tuple(sorted((r,5-r-p) for r,p in A))
        for p0 in range(6-s-r0):
            q0 = 5-s-r0-p0
            if (p0,A)>(q0,rev):
                continue
            types = [0]*p0+[1]*s+[2]*q0+[3]*r0
            for r,p in A:
                types += [0]*p+[2]*(5-r-p)+[3]*r
            z = hall_row(types)
            cost = dot(z,h)*60
            counts[s] += 1
            mins[s] = min(mins.get(s,cost),cost)
            submit(z,('Hall',s,r0,p0,A))
    print("Hall intersection size",s,"templates",counts[s],
          "exact minimum charge",str(mins[s]),flush=True)
print("distinct Hall rows",len(rows),"elapsed",round(monotonic()-start,1),flush=True)

def eq(n,s):
    q,r = divmod(s,n)
    return [q]*(n-r)+[q+1]*r
def profile(a,cap=None):
    t = sum(a)
    M = sum(x*(5-x) for x in a)
    E = t*(25-t)-M
    assert E%2==0
    b = M if cap is None else min(M,cap)
    z = max(0,E//2-b)
    return eq(t,z),eq(25-t,z)
profiles = [a for a in combinations_with_replacement(range(6),5)
            if 3<=sum(a)<=12 and max(a)*2<=sum(a)]
rawbad = []
for a in profiles:
    u,v = profile(a)
    z = row(u+v)
    if sum(a)>=6:
        submit(z,('cut',a))
    if dot(z,h)<1:
        rawbad.append(a)
print("only coarse profiles below 60:",rawbad)
assert rawbad == [(0,0,1,1,1),(0,1,1,1,1),(1,1,1,1,1)]

# Rational dual of the coarse LP restricted to Hall and 6<=t<=12.
# HiGHS merely locates its support; the following inequalities and
# primal-dual equality are checked solely as integers/rationals.
mu = tuple(F(25*sum(comb(20,b)*max(abs(b-10)-j,0)
                     for b in range(21)),2**20) for j in range(10))
R = sorted(rows)
lp = linprog(np.array(mu,float),A_ub=-np.array(R,float),
             b_ub=-np.ones(len(R)),bounds=(0,None),method="highs")
assert lp.success
dual = [(r,F(float(-y)).limit_denominator(10**8)) for r,y in
        zip(R,lp.ineqlin.marginals) if y < -1e-10]
assert all(y>0 for r,y in dual)
assert all(sum(y*r[j] for r,y in dual)<=mu[j] for j in range(10))
obj = dot(mu,h)
assert min(dot(r,h) for r in R)>=1 and sum(y for r,y in dual)==obj
for r,y in dual:
    print("dual weight",str(y),"hinge row",r,"witness",rows[r])

# Prove the only extra rainbow bound needed: if labels i,j are active,
# opposite insertions force all i-successors to have label j-1, or all
# j-successors to have label i-1. f=-1 allows a nonuniform/absent label.
for t in range(3,6):
    surviving = []
    for b in range(2,t+1):
        for I in combinations(range(t),b):
            for vals in product((-1,)+I,repeat=b):
                f = dict(zip(I,vals))
                if any(f[i]!=(j-1)%t and f[j]!=(i-1)%t
                       for i,j in combinations(I,2)):
                    continue
                cycles = set()
                for i in I:
                    P = []
                    while i!=-1 and i not in P:
                        P.append(i)
                        i=f[i]
                    if i!=-1:
                        cycles.add(frozenset(P[P.index(i):]))
                # A nonempty closed label orbit covers the single cycle D.
                if any(S!=set(I) for S in cycles):
                    continue
                assert cycles and b<=3
                surviving.append((I,vals))
    print("rainbow length",t,"possible multiple-label orbits",surviving)
    # Such an orbit consumes only b successor colors, and A used one of
    # each. Thus |D|<=4b<=12. If |D|>12, at most one label and 4 arcs.

# A shorter proof needs no enumeration of ordered lengths. Four or more
# cycles: the first two versus the rest both have >=6 vertices. Three
# cycles: use a cut at an end of size >=6, or both ends have size <=5.
small = [a for a in profiles if sum(a)<=5]
def charge(xs):
    return sum(W[abs(x)] for x in xs)
for t in (3,4,5):
    dist = []
    for a in small:
        if sum(a)==t:
            x,y = profile(a,4 if a in rawbad else None)
            dist.append(charge(x+y))
    print("two cycles, short end",t,"minimum refined bound",min(dist))
    assert min(dist)>=60
for t,u in combinations_with_replacement((3,4,5),2):
    vals = []
    for a,b in product(small,repeat=2):
        if (sum(a),sum(b))!=(t,u):
            continue
        # The middle cycle has >=15 vertices, the other end has <=5.
        x,_ = profile(a,4+u if a in rawbad else None)
        y,_ = profile(b,4+t if b in rawbad else None)
        vals.append(charge(x+y))
    print("three cycles, short ends",(t,u),"minimum disjoint-end bound",min(vals))
    assert min(vals)>=60
print("minimum coarse bound for sides >=6:",
      min(charge(sum(profile(a),[])) for a in profiles if sum(a)>=6))

sharp = [(v,u) if u==0 else (u,v) for u,v in regular]
d = Counter(u for u,v in sharp)
hist = sorted(Counter(d[v] for v in range(25)).items())
assert hist == [(0,1),(10,14),(11,10)]
print("sharp nonregular local sink: outdegree histogram",hist,
      "charge",charge([d[v]-10 for v in range(25)]))
print("normalized binomial mean",obj,"success fraction lower bound",1-obj,
      "elapsed",round(monotonic()-start,1))
```
