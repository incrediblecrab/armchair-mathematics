```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
import base64, zlib, struct
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

# NPN orbits: permutation closure, then input translations, then output negation.
def representatives(n, candidates):
    N = 1 << n
    full = (1 << N) - 1
    sw = [(1<<i, sum(1<<x for x in range(N) if x>>i&3 == 1)) for i in range(n-1)]
    fl = [(1<<i, sum(1<<x for x in range(N) if not x>>i&1)) for i in range(n)]
    remaining = set(candidates)
    out = []
    while remaining:
        a = remaining.pop()
        out.append(a)
        orbit = {a}
        frontier = [a]
        while frontier:
            u = frontier.pop()
            for h,m in sw:
                z = (u ^ (u>>h)) & m
                v = u ^ z ^ (z<<h)
                if v not in orbit:
                    orbit.add(v)
                    frontier.append(v)
        for h,m in fl:
            orbit.update([((v&m)<<h) | ((v>>h)&m) for v in orbit])
        remaining.difference_update(orbit)
        remaining.difference_update(full^v for v in orbit)
    return sorted(out)

# Four-variable Mobius coefficients. The packing is linear and injective on
# all coefficient vectors being compared (quadratic entries are in [-2,2]).
groups = defaultdict(list)
groups23 = defaultdict(list)
sig = {}
for a in range(1<<16):
    t = [(a>>x)&1 for x in range(16)]
    for h in (1,2,4,8):
        for x in range(16):
            if x&h: t[x] -= t[x^h]
    if t[15]: continue
    c = tuple(t[x] for x in (7,11,13,14))
    q = sum(t[x]*16**i for i,x in enumerate((3,5,6,9,10,12)))
    sig[a] = c,q
    groups[c].append(a)
    groups23[c,q].append(a)

r4 = representatives(4,sig)
r5 = representatives(5,(a | (b<<16) for a in r4 for b in groups[sig[a][0]]))
def extend5():
    for a in r5:
        l,h = a&65535,a>>16
        c,ql = sig[l]
        _,qh = sig[h]
        for e in groups[c]:
            for f in groups23.get((c,sig[e][1]+qh-ql),()):
                yield a | (e<<32) | (f<<48)
r6 = representatives(6,extend5())
def essential(a):
    return sum(any(((a>>x)^(a>>(x^(1<<i))))&1 for x in range(64)) for i in range(6))
print("NPN reps <=3 in 4,5,6:",len(r4),len(r5),len(r6))
print("6-input essential arity histogram",sorted(Counter(map(essential,r6)).items()))
assert sum(essential(a)==6 for a in r6)==322
print("catalogue packed, zlib/base85 little-endian uint64:")
print(base64.b85encode(zlib.compress(b''.join(struct.pack('<Q',a) for a in r6),9)).decode())

# Axis LP; exact rational post-verification for each representative.
axis = []
for free in range(64):
    dirs = [u for u in range(64) if u&free==u]
    for b in range(64):
        if b&free: continue
        xs = tuple(b^u for u in dirs)
        axis.append((sum(1<<x for x in xs),xs,len(xs)*(6-free.bit_count())))
def axis_solve(a):
    A = [(m,xs,c) for m,xs,c in axis if a&m in (0,m)]
    rs,ptr = [],[0]
    for _,xs,_ in A:
        rs.extend(xs)
        ptr.append(len(rs))
    M = csc_matrix((np.ones(len(rs)),rs,ptr),shape=(64,len(A)))
    sol = linprog([c for _,_,c in A],A_eq=M,b_eq=np.ones(64),bounds=(0,None),method='highs-ds')
    assert sol.success
    rat = lambda r: Q(float(r)).limit_denominator(10**6)
    y = [rat(v) for v in sol.eqlin.marginals]
    cov = [Q(0)]*64
    cost = Q(0)
    for (_,xs,c),v in zip(A,sol.x):
        assert sum(y[x] for x in xs)<=c
        if v>1e-8:
            w = rat(v)
            cost += w*c
            for x in xs: cov[x]+=w
    assert cov==[1]*64 and cost==sum(y)
    return cost/64
av = [(axis_solve(a),a) for a in r6]
am = max(v for v,a in av)
print("axis maximum",am,"maximizers",[hex(a) for v,a in av if v==am])
print("axis >3 count",sum(v>3 for v,a in av))

# All singleton/pair flats give an orientation-dependent explicit cover by
# pairing extremes of T within each color, leaving the middle as a singleton.
T = [6-2*x.bit_count() for x in range(64)]
orders = [sorted(range(64),key=lambda x:T[x^h]) for h in range(32)]
def paircost(a,h):
    total = 0
    for b in (0,1):
        ts = [T[x^h] for x in orders[h] if a>>x&1==b]
        total += sum((s+t)**2 for s,t in zip(ts,reversed(ts)))
    return Q(total,256)
pv = [(paircost(a,h),a,h) for a in r6 for h in range(32)]
print("pair cover maximum",max(pv)[0],"number not resolved against 11/4:",
      sum(v>Q(11,4) for v,_,_ in pv))
print("pair cover levels >=11/4:",
      sorted(Counter(v for v,_,_ in pv if v>=Q(11,4)).items()))
print("candidates above 11/4 (first 40):",
      [(str(v),hex(a),h) for v,a,h in sorted(pv,reverse=True)[:40] if v>Q(11,4)])
```
