```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial
import networkx as nx
import numpy as np

def L(m, r):
    return sum(comb(m, i) for i in range(r + 1))

def K(m, t):
    if t == 0:
        return 1 << m
    r, e = divmod(m - t, 2)
    return (1 << e) * L(t + 2*r, r)

@cache
def prefixes(d):
    masks = np.arange(1 << d, dtype=np.int32)
    pop = np.array([s.bit_count() for s in range(1 << d)], dtype=np.int8)
    H = np.zeros((1 << d, 1 << d), dtype=np.int8)
    for k in range(1, d + 1):
        u = pop[masks & ((1 << k) - 1)]
        np.maximum(H, u[:, None] + u[None, :] - k, out=H)
    return masks, pop, H

# Independently compute the positive interior layer caps; the largest
# smaller-slack graph needed here has d=7, not d=9.
@cache
def middle_max(p, q):
    if p > q:
        return middle_max(q, p)
    if p == 0:
        return K(11, q)
    d = 11 - p - q
    masks, pop, H = prefixes(d)
    V = [(a, int(s), b)
         for a in range(min(p, d//2) + 1)
         for b in range(min(q, d//2 - a) + 1)
         for s in masks[H.diagonal() >= np.maximum(2*a, 2*pop + 2*b - d)]]
    a, s, b = np.array(V, dtype=np.int32).T
    k = pop[s].astype(np.int32) + b
    adj = H[s[:, None], s] >= np.maximum(a[:, None] + a, k[:, None] + k - d)
    assert np.all(adj.diagonal())
    groups = {}
    for i, row in enumerate(np.packbits(adj, axis=1)):
        groups.setdefault(row.tobytes(), []).append(i)
    groups = list(groups.values())
    reps = [g[0] for g in groups]
    G = nx.from_numpy_array(adj[np.ix_(reps, reps)])
    G.remove_edges_from(list(nx.selfloop_edges(G)))
    weight = [sum(comb(p, V[i][0]) * comb(q, V[i][2]) for i in g) for g in groups]
    result = max(sum(weight[i] for i in clique) for clique in nx.find_cliques(G))
    benchmark = max(K(m, p)*K(11-m, q) for m in range(p, 12-q))
    print("interior cap", (p, q), "vertices/twin classes", (len(V), len(groups)),
          "exact maximum/product", (result, benchmark), flush=True)
    return result

layers = [(a, b) for a in range(5) for b in range(5-a)]
caps = [middle_max(2*a, 2*b) for a, b in layers]
print("layer caps (a,b,M)", [(*ab, m) for ab, m in zip(layers, caps)])
c = tuple(sum(m * factorial(5-a)//factorial(b)
              for (a, b), m in zip(layers, caps) if 5-a-b == j)
          for j in range(1, 6))
def ratio(q):
    return sum(Fraction(v, (q-4)**j) for j, v in enumerate(c, 1))

print("coefficients", c)
print("cutoff check", [(q, ratio(q), 1-ratio(q)) for q in (299, 300)])
assert c == (282, 3796, 28512, 111168, 245760)
assert ratio(299) >= 1 > ratio(300)

d = 11
masks, pop, H = prefixes(d)
# A single check on all 2048^2 ordered pairs, diagonal included:
# intersection >= H, and common omissions = intersection + 11-|S|-|T|.
assert np.all(H <= pop[masks[:, None] & masks])
T = [(r, (1 << (2*r+e)) - 1, 5-r) for r in range(6) for e in range(2)]
def passes(v, w):
    a, s, b = v
    x, u, y = w
    return int(H[s,u]) >= max(a+x, s.bit_count()+u.bit_count()+b+y-11)
assert all(passes(v, w) == (abs(i-j) <= 1)
           for i, v in enumerate(T) for j, w in enumerate(T))
for a in range(6):
    b = 5-a
    keep = masks[H.diagonal() >= np.maximum(2*a, 2*pop+2*b-11)]
    assert list(keep) == [s for x, s, y in T if (x, y) == (a, b)]

# Branch 0: no quintic. Other branches: the named quintic and no other.
# For each lower layer also discard all traces not passing the forced vertex.
branches = [None] + T
branch_caps = []
for t in branches:
    row = []
    for (a, b), m in zip(layers, caps):
        eligible = H.diagonal() >= np.maximum(2*a, 2*pop + 2*b - 11)
        if t is not None:
            x, u, y = t
            eligible &= H[u] >= np.maximum(a+x, pop+u.bit_count()+b+y-11)
        row.append(min(m, int(np.count_nonzero(eligible))))
    branch_caps.append(row)

@cache
def splits(p, q):
    return tuple(2*L(p+2*r, r)*L(q+2*(5-r), 5-r) for r in range(6))

@cache
def upper(p, q):
    weights = [comb(p,a)*comb(q,b) for a,b in layers]
    ans = []
    for t, row in zip(branches, branch_caps):
        extra = 0 if t is None else comb(p,t[0])*comb(q,t[2])
        if t is not None and extra == 0:
            ans.append(0)
        else:
            ans.append(extra + sum(x*y for x,y in zip(row,weights)))
    return tuple(ans)

def tie_key(pq):
    p, q = pq
    first, second = sorted(splits(p,q), reverse=True)[:2]
    return Fraction(first-second, first), q, p

domain = [(p,q) for q in range(2,300) for p in range(2,q+1)]
priority = sorted(domain, key=tie_key)
print("nearest product ties: (p,q,B,zero-upper,worst-single-upper)")
for p,q in priority[:10]:
    u = upper(p,q)
    print(p, q, max(splits(p,q)), u[0], max(u[1:]))

# Each passing leaf certifies the triangle-clipped rectangle: every weight
# is nondecreasing and the lower-corner benchmark is attainable throughout.
cert_leaves = 0
cert_pairs = 0
hard = []
def visit(pl, ph, ql, qh):
    global cert_leaves, cert_pairs
    ph, ql = min(ph,qh), max(ql,pl)
    if pl > ph or ql > qh:
        return
    if max(upper(ph,qh)) <= max(splits(pl,ql)):
        cert_leaves += 1
        cert_pairs += sum(qh-max(ql,p)+1 for p in range(pl,ph+1))
    elif pl == ph and ql == qh:
        hard.append((pl,ql))
    elif ph-pl >= qh-ql:
        mid = (pl+ph)//2
        visit(pl,mid,ql,qh)
        visit(mid+1,ph,ql,qh)
    else:
        mid = (ql+qh)//2
        visit(pl,ph,ql,mid)
        visit(pl,ph,mid+1,qh)
visit(2,299,2,299)
assert cert_pairs + len(hard) == len(domain)
print("rectangle leaves/certified pairs/unresolved pairs", cert_leaves, cert_pairs, len(hard))
if hard:
    failed = Counter(i for p,q in hard for i,u in enumerate(upper(p,q))
                     if u > max(splits(p,q)))
    print("unresolved by branch (0=none; 1+2r+e=forced)", sorted(failed.items()))
    print("largest unresolved q and p", max(q for p,q in hard), max(p for p,q in hard))
    print("first unresolved near ties (p,q,B,U0,Umax)")
    for p,q in sorted(hard,key=tie_key)[:15]:
        u = upper(p,q)
        print(p, q, max(splits(p,q)), u[0], max(u))
```
