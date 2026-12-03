```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import networkx as nx

def distances(S):
    paths = dict(nx.all_pairs_shortest_path_length(S))
    return [[paths[i][j] for j in range(len(S))] for i in range(len(S))]

def leaf_counts(S, targets):
    return [d - S.degree(i) for i, d in enumerate(targets)]

def quotient(d, a):
    # One cell per core vertex and one per nonempty sibling group.
    k = len(a)
    J = [j for j in range(k) if a[j]]
    Q = [d[i][:] + [(d[i][j]+1)*a[j] for j in J] for i in range(k)]
    Q += [[v+1 for v in d[i]] +
          [(d[i][j]+2)*a[j] - 2*(i == j) for j in J] for i in J]
    return Q

def cw(Q, m=48):
    x = [1]*len(Q)
    for step in range(m+1):
        y = [sum(v*w for v,w in zip(row,x)) for row in Q]
        if step == m:
            r = [F(v,w) for v,w in zip(y,x)]
            return min(r), max(r)
        x = y

def greedy_core(targets):
    S = nx.empty_graph(len(targets))
    j = 1
    for i, t in enumerate(targets):
        for _ in range(t - (i != 0)):
            if j == len(targets):
                return S
            S.add_edge(i,j)
            j += 1
    assert j == len(targets)
    return S

def interval(S, targets):
    a = leaf_counts(S, targets)
    assert min(a) >= 0 and len(a)+sum(a) == 44
    return cw(quotient(distances(S),a))

def key(S, targets):
    def rooted(i,p):
        return (targets[i],tuple(sorted(rooted(j,i) for j in S[i] if j != p)))
    return min(rooted(i,-1) for i in nx.center(S))

def out(lo, hi, digits=12):
    b = 10**digits
    def fmt(z):
        return f"{'-' if z<0 else ''}{abs(z)//b}.{abs(z)%b:0{digits}d}"
    return (fmt((lo*b).__floor__()), fmt((hi*b).__ceil__()))

A = [6]*8 + [3]
B = [6]*8 + [2]*2
C, G = greedy_core(A), greedy_core(B)
H = G.copy()
H.remove_edge(1,9)
H.add_edge(2,9)
cl,cu = interval(C,A)
bl,bu = interval(G,B)
hl,hu = interval(H,B)
gb = key(G,B)
assert key(H,B) != gb
# The larger cutoff retains enough placements to certify the closest
# non-breadth-first rival too, not just exclude counterexamples.
cut = max(cu,bu,hu)
print("C (m=48):",out(cl,cu), "BFS:",out(bl,bu), "second seed:",out(hl,hu))
print("simple rational upper(C):",F((cu*10**12).__ceil__(),10**12))

stats = Counter()
seen = {}
min_excluded = None
for S in nx.nonisomorphic_trees(10):
    stats["cores"] += 1
    d = distances(S)
    ds = [S.degree(i) for i in range(10)]
    for i,j in combinations(range(10),2):
        stats["tried"] += 1
        t = [6]*10
        t[i] = t[j] = 2
        a = [v-w for v,w in zip(t,ds)]
        if min(a) < 0:
            continue
        stats["valid"] += 1
        assert sum(a) == 34
        # Core transmission is sum_v d(i,v)(1+a_v) + number of leaves.
        # Crossing to an adjacent leaf increases transmission by n-2.
        z = [34+sum(v*(1+w) for v,w in zip(row,a)) for row in d]
        ss = sum(v*v + w*(v+42)**2 for v,w in zip(z,a))
        if ss*cu.denominator**2 >= 44*cu.numerator**2:
            stats["excluded_by_C_norm"] += 1
        else:
            stats["survive_C_norm"] += 1
        if ss*cut.denominator**2 > 44*cut.numerator**2:
            min_excluded = ss if min_excluded is None else min(min_excluded,ss)
            continue
        stats["retained_for_ranking"] += 1
        k = key(S,t)
        if k not in seen:
            Q = quotient(d,a)
            r = [sum(row) for row in Q]
            assert ss == sum(v*v for v in r[:10]) + sum(
                w*v*v for w,v in zip((w for w in a if w),r[10:]))
            l,u = cw(Q)
            seen[k] = (l,u,sorted(tuple(sorted(e)) for e in S.edges()),(i,j),ss)
print("counts (assignments before automorphism reduction):",dict(stats))
print("distinct retained:",len(seen),"min discarded sum(t^2):",min_excluded)
assert stats["cores"] == 106 and stats["tried"] == 4770
assert gb in seen and key(H,B) in seen

for name, pool in [("all",seen),("non-BFS",{k:v for k,v in seen.items() if k != gb})]:
    k = min(pool,key=lambda k:pool[k][1])
    l,u,edges,pair,ss = pool[k]
    competitors = [v[0] for h,v in pool.items() if h != k]
    separated = all(u < v for v in competitors) and (
        min_excluded is None or min_excluded*u.denominator**2 > 44*u.numerator**2)
    print(name,"minimum rho:",out(min(v[0] for v in pool.values()),u),
          "unique shape certified:",separated,"BFS:",k==gb)
    print("gap from C:",out(min(v[0] for v in pool.values())-cu,u-cl),
          "core edges:",edges,"degree-2 pair:",pair,"sum(t^2):",ss)
    if u < cl:
        print("WINNING CERTIFICATE upper(T), lower(C):",u,cl)
print("all retained strictly above C:",all(v[0]>cu for v in seen.values()))
```
