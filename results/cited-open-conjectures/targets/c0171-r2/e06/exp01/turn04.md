```python
from collections import Counter
from functools import lru_cache
from math import isqrt, lcm
import networkx as nx
import sympy as s

# Test a finite-order consequence of the one-core reduction.
# B is bridgeless. G has short marks and optionally a single length-2 arm.
# M = sum_uv (1/d_u + 1/d_v)/sqrt(d_u*d_v).
# A = R(G) - R(B with just the length-2 arm, if present).
# K = sum_{e in E(B)} [R(G-e)-R(G)].
#
# The proposed certificate is M + 8K <= 5A + L, with L=0 for short
# arms only, and L=9/(2*sqrt(2*d_x)) + 3/(2*sqrt(2)) for a long root x.
# Compute K by actually deleting edges, not by using its derivation.
S = lcm(*range(1,11))
Q = 10**22

@lru_cache(None)
def terminal(p):
    z = isqrt(Q*Q//p)
    return z, z+(z*z*p != Q*Q)

def sign(C):
    lo = hi = 0
    for p,k in C.items():
        a,b = terminal(p)
        lo += k*(a if k>=0 else b)
        hi += k*(b if k>=0 else a)
    if lo > 0: return 1
    if hi < 0: return -1
    if lo == hi == 0: return 0
    t = s.sign(s.simplify(sum(k/s.sqrt(p) for p,k in C.items() if k)))
    assert t in (-1,0,1)
    return int(t)

def R(G):
    return Counter(dict((p,S*k) for p,k in
                        Counter(G.degree(u)*G.degree(v) for u,v in G.edges()).items()))

def add(C,D,k):
    for p,v in D.items(): C[p] += k*v

tested = Counter()
for B in nx.graph_atlas_g():
    b = len(B)
    if not 3 <= b <= 7 or not nx.is_connected(B) or list(nx.bridges(B)): continue
    for x in [None,*B]:
        F = B.copy()
        if x is not None: nx.add_path(F,[x,b,b+1])
        rf = R(F)
        # Exhaustive through order 5, plus deterministic sparse and dense
        # placements at orders 6 and 7 (on every bridgeless atlas core).
        masks = range(1<<b) if b<=5 else {0, 1, (1<<b)-1, sum(1<<i for i in range(0,b,2))}
        for mask in masks:
            G = F.copy()
            marks = [i for i in B if mask>>i&1]
            G.add_edges_from((i,len(F)+j) for j,i in enumerate(marks))
            rg = R(G)
            E = Counter()
            add(E,rg,5)
            add(E,rf,-5)
            if x is not None:
                E[2*G.degree(x)] += 9*S//2
                E[2] += 3*S//2
            for u,v in G.edges():
                d,e = G.degree(u),G.degree(v)
                E[d*e] -= S//d + S//e
            for u,v in B.edges():
                G.remove_edge(u,v)
                add(E,R(G),-8)
                add(E,rg,8)
                G.add_edge(u,v)
            assert sign(E)>=0, (sorted(B.edges()),x,marks,E)
            tested[b, x is not None] += 1
print("Direct M+8K certificate checks by (core order, long arm):",sorted(tested.items()),flush=True)

# Derivation: W_v=sum_{uv in B} 1/sqrt(d_u*d_v); k=deg_B(v),
# d=deg_G(v), c=sqrt(d/(d-1))-1, t=d-k. Summing edge deletions
# contributes [(k-1)c-1/2]W_v + kc * (sum of external weights at v).
# (d-1)c = 1/2 - 1/[2(sqrt(d)+sqrt(d-1))^2] < 1/2-1/(8d).
# A short mark contributes at most 5/sqrt(d)-8c W_v to M+8K,
# with another -8c/sqrt(d) available if the long arm is also there.
# When adding that mark, intermediate core-neighbor reciprocals are
# at most sqrt(3/2) times the final ones. Thus the bound is at most
# 5 times its actual increment (5*sqrt(3/2)<8); the shared-root
# discount also covers the unchanged long-arm neighbor. The other
# contributions are at most L as stated above.
assert 25*3 < 64*2

# A minimal violation has K>0 if the core has cycle rank >=2.
# Removing all final leaves at once lowers radius by at most one.
# Thus A<1 (short only); with a long arm at core degree k, A<1-T,
# T=1/sqrt(2)-(1-1/sqrt(2))/sqrt(k+1), its terminal trimming gain.
# This gives M<5 for short only. For mixed, both upper-bound terms
# decrease with k, and worst k=2 gives the expression below.
root2 = s.sqrt(2)
def mixed(k):
    return 5*(1-1/root2+(1-1/root2)/s.sqrt(k+1)) + s.Rational(9,2)/s.sqrt(2*(k+1)) + 3/(2*root2)
assert (s.Rational(521,100)-mixed(2)).is_positive
assert (5-mixed(3)).is_positive
print("Exact worst mixed M ceiling:",s.simplify(mixed(2)))

# Independent necessary metric inequalities, n=order and d=maximum degree:
# U=sum_v 1/sqrt(d_v) <= sqrt(d)*M, and 2R >= sum_v sqrt(d_v)/sqrt(d).
# Hence n^2 <= 2R*d*M < 2r*d*M. Also 2r <= n-d+2 (spanning tree
# containing the d-edge star). For a diametral BFS layering, throw
# away levels within 3 of the level of a maximum-degree vertex. At
# least p=max(0,r-6) levels remain. Pick one vertex on each of p levels.
# Their radius-two layer windows avoid the maximum-degree closed star.
# With q=n-d-1, sums of window sizes minus one are <=3q-p,5q-p for
# the radius-one and radius-two windows. For a selected v, its row
# of M is >=1/sqrt((window1-1)*(window2-1)). Each unselected row
# is >=1/d. Two Cauchy inequalities give the exact fourth-power test.
#
# This finite loop is exhaustive: writing M<521/100<21/4, the weaker
# window test gives r <= 6+sqrt(sqrt(15)*M*(n-d)). Combining with
# n^2<2r*d*M and (d/n)^2*(1-d/n)<=4/27 gives n<63+19*sqrt(n).
# For n>=512 this is impossible.
assert 4 * (s.Rational(21,4))**3 * 4 * s.Rational(4,27) < 19**2
assert (512-63)**2 > 19**2*512

def feasible(N,D,a,b):
    # Upper ceiling M <= a/b. Strict lower bound on radius.
    r = N*N*b//(2*D*a)+1
    if 2*r>N-D+2: return False
    p=max(0,r-6)
    if not p: return True
    q=N-D-1
    if p>q: return False
    z=a*D-b*(N-p)
    if z<=0: return False
    return (p*p*b*D)**2 < z*z*(3*q-p)*(5*q-p)

for label,a,b in [("short only, or long root of core degree >=3",5,1),
                  ("arbitrary reduced arms",521,100)]:
    pts=[(n,d) for n in range(3,512) for d in range(2,n) if feasible(n,d,a,b)]
    print(label,"largest possible order:",max(n for n,d in pts),
          "largest possible maximum degree:",max(d for n,d in pts),
          "all maximum-order (n,Delta) pairs:",[z for z in pts if z[0]==pts[-1][0]])
```
