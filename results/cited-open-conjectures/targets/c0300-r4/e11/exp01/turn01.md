```python
from collections import Counter
from fractions import Fraction
from itertools import chain
from math import lcm
from shutil import which
from time import monotonic

import numpy as np
from scipy.optimize import linprog

start = monotonic()
print("Available census generators:",
      {s: which(s) for s in ("plantri", "fullgen", "geng", "nauty-geng")},
      flush=True)

# First exhaustive kernel family: all prisms C_k x K_2 at order 27.
# On a prism face, three subdivision vertices cannot be pairwise within
# boundary distance two: its expanded length would be at least seven,
# and three consecutive subdivisions are forbidden. Two subdivisions on
# different edges of the face must be on incident edges.
def prism_placements(k, d):
    if d > k + 2:  # each subdivision is on two faces; each face holds <= 2
        return
    zero = (0,) * k
    rings = {zero}
    for i in range(k):
        for m in (1, 2):
            t = list(zero)
            t[i] = m
            rings.add(tuple(t))
        t = list(zero)
        t[i] = t[(i + 1) % k] = 1
        rings.add(tuple(t))
    rings = sorted(rings)
    actions = []
    for sign in (1, -1):
        for c in range(k):
            vertices = tuple((c + sign*i) % k for i in range(k))
            edges = tuple((j - (sign == -1)) % k for j in vertices)
            actions.append((vertices, edges))
    seen = set()
    for top in rings:
        for bot in rings:
            left = d - sum(top) - sum(bot)
            if left < 0 or (top, bot) in seen or any(a*b for a,b in zip(top,bot)):
                continue
            stabilizer = set()
            for vp, ep in actions:
                a = tuple(top[i] for i in ep)
                b = tuple(bot[i] for i in ep)
                seen.update(((a,b), (b,a)))
                if (top,bot) in ((a,b), (b,a)):
                    stabilizer.add(vp)
            side = [a+b for a,b in zip(top,bot)]
            cap = [2-max(side[i-1],side[i]) for i in range(k)]
            r = [0]*k
            def gen(i, rem):
                if rem == 0:
                    t = tuple(r)
                    if all(t <= tuple(t[j] for j in p) for p in stabilizer):
                        yield top, bot, t
                    return
                if i == k or 2*((k-i+1)//2) < rem:
                    return
                yield from gen(i+1, rem)
                if (i and r[i-1]) or (i == k-1 and r[0]):
                    return
                for m in range(1, min(cap[i],rem)+1):
                    r[i] = m
                    yield from gen(i+1, rem-m)
                r[i] = 0
            yield from gen(0,left)

def build(k, placement):
    adj = [0]*27
    nextv = 2*k
    marks = []
    for layer, counts in enumerate(placement):
        for i,m in enumerate(counts):
            if layer < 2:
                a,b = layer*k+i, layer*k+(i+1)%k
            else:
                a,b = i,k+i
            path = [a,*range(nextv,nextv+m),b]
            if m:
                marks.append((m,nextv))
            nextv += m
            for v,w in zip(path,path[1:]):
                adj[v] |= 1<<w
                adj[w] |= 1<<v
    assert nextv == 27 and all(2 <= n.bit_count() <= 3 for n in adj)
    return adj, min(marks)[1]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def maximal_sets(adj, allowed):
    co = [allowed & ~(a | 1<<i) for i,a in enumerate(adj)]
    def bk(I,P,X):
        if not P:
            if not X:
                yield I
            return
        pivot = max(bits(P|X), key=lambda v: (P&co[v]).bit_count())
        todo = P & ~co[pivot]
        while todo:
            b = todo & -todo
            v = b.bit_length()-1
            yield from bk(I|b,P&co[v],X&co[v])
            P ^= b
            X |= b
            todo ^= b
    yield from bk(0,allowed,0)

def integers(values):
    f = [Fraction(float(t)).limit_denominator(10**6) for t in values]
    den = lcm(*(x.denominator for x in f))
    return den, [x.numerator*(den//x.denominator) for x in f]

def separator(adj):
    F = (1<<27)-1
    sets = np.array(list(maximal_sets(adj,F)),dtype=np.int64)
    mat = ((sets[:,None] >> np.arange(27)) & 1).astype(np.int8)
    lp = linprog(-np.ones(27), A_ub=mat, b_ub=np.ones(len(sets)),
                 bounds=(0,None),method="highs-ds")
    assert lp.success, lp.message
    _, w = integers(lp.x)
    assert min(w) >= 0
    def all_weights(P, weight):
        if not P:
            yield weight
        else:
            b = P & -P
            v = b.bit_length()-1
            yield from all_weights(P^b,weight)
            yield from all_weights(P & ~(b|adj[v]),weight+w[v])
    M = max(all_weights(F,0))
    assert 8*M < 3*sum(w), ("no exact separator",w,M)
    print("STRICT SEPARATOR",w,"M",M,"W",sum(w),
          "edges",[(i,j) for i,a in enumerate(adj) for j in bits(a) if i<j],
          flush=True)
    raise SystemExit

def optimize(adj,x):
    F = (1<<27)-1
    u,v = bits(adj[x])
    C = F & ~((1<<x)|(1<<u)|(1<<v))
    U,V = adj[u]&C, adj[v]&C
    assert not U&V  # subdividing a prism edge cannot put x on a four-cycle
    # Every independent set can be enlarged without losing either of its
    # true availability events, by forbidding precisely their neighborhoods.
    sets = np.array(sorted(set(chain.from_iterable(
        maximal_sets(adj,C & ~z) for z in {0,U,V,U|V}))),dtype=np.int64)
    A,B = (sets&U)==0, (sets&V)==0
    J = (A&B).astype(np.int8)
    D = np.vstack((((sets[None,:] >> np.array(list(bits(C)))[:,None]) & 1),
                   A,B)).astype(np.int8)
    lp = linprog(-J,A_ub=-D,b_ub=np.full(len(D),-3/8),
                 A_eq=np.ones((1,len(sets))),b_eq=[1],
                 bounds=(0,None),method="highs-ds")
    if lp.status == 2:
        separator(adj)
    assert lp.success,lp.message
    pos = np.flatnonzero(lp.x > 0)
    T,h = integers(lp.x[pos])
    mass = D[:,pos].astype(object) @ np.array(h,dtype=object)
    assert sum(h)==T and min(h)>=0 and 8*min(mass)>=3*T
    lower = Fraction(sum(int(J[j])*t for j,t in zip(pos,h)),T)
    den,y = integers(-lp.ineqlin.marginals)
    assert min(y)>=0
    price = den*J.astype(object)
    for row,t in zip(D,y):
        if t:
            price += t*row.astype(object)
    upper = Fraction(8*int(max(price))-3*sum(y),8*den)
    assert lower == upper, ("uncertified optimum",lower,upper)
    if 8*lower < 1:
        separator(adj)
    return lower, (x,u,v,T,tuple(mass[-2:]),
                   [(hex(int(sets[j])),t) for j,t in zip(pos,h) if t],
                   den,y)

orders = (1,3,9,7,5,11,13)
families = {d:list(prism_placements((27-d)//2,d)) for d in orders}
print("Prism graph classes by subdivision count:",
      {d:len(families[d]) for d in orders},flush=True)
# The marked core with its two port sets reconstructs the original graph.
# Thus inequivalent prism placements cannot give isomorphic marked cores:
# suppressing degree-two vertices recovers the uniquely embedded prism, whose
# full automorphism group here is dihedral times layer swap.
hist = {d:Counter() for d in orders}
best = None
for i in range(max(map(len,families.values()))):
    if monotonic()-start > 265:
        break
    for d in orders:
        if i >= len(families[d]):
            continue
        k = (27-d)//2
        placement = families[d][i]
        adj,x = build(k,placement)
        p,cert = optimize(adj,x)
        hist[d][str(p)] += 1
        score = (p,len(cert[5]),cert[3])
        if best is None or score < best[0]:
            best = (score,k,placement,cert)
print("Exactly certified optima by d:",
      {d:dict(hist[d]) for d in orders},flush=True)
print("Untested by d:",
      {d:len(families[d])-sum(hist[d].values()) for d in orders})
print("Smallest optimum witness: (score,k,(top,bottom,rungs),"
      "(x,u,v,T,(A_count,B_count),core_mask_multiplicities,dual_den,dual_nums))")
print(best)
```
