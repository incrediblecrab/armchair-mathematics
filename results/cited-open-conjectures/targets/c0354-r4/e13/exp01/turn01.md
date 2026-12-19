```python
from math import comb
from fractions import Fraction
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
import networkx as nx

s = 10
pref = [tuple((u >> (s-k)).bit_count() for k in range(s+1))
        for u in range(1 << s)]

def limits(u, v):
    h = max(x+y-k for k, (x, y) in enumerate(zip(pref[u], pref[v])))
    return h, s-u.bit_count()-v.bit_count()+h

labels = []
for i in range(5):
    for u in range(1 << s):
        h, z = limits(u, u)
        if 2*i <= h and 2*(4-i) <= z:
            labels.append((u, i))
assert Counter(i for u, i in labels) == {i: 12 for i in range(5)}

G = nx.Graph()
G.add_nodes_from(range(len(labels)))
for a, (u, i) in enumerate(labels):
    for b in range(a):
        v, j = labels[b]
        h, z = limits(u, v)
        if u != v and i+j <= h and 8-i-j <= z:
            G.add_edge(a, b)

profiles = Counter()
for clique in nx.find_cliques(G):
    count = Counter(labels[a][1] for a in clique)
    profiles[tuple(count[i] for i in range(5))] += 1
front = sorted(t for t in profiles if not any(
    t != r and all(x <= y for x, y in zip(t, r)) for r in profiles))
print("vertices, distinct traces, edges, maximal cliques, profiles, Pareto profiles:",
      len(labels), len(set(u for u, i in labels)), G.number_of_edges(),
      sum(profiles.values()), len(profiles), len(front))
print("Pareto profiles in increasing i order:", front)

@cache
def K(d, t):
    k, free = divmod(d-t, 2)
    return (1 << free) * sum(comb(d-free, a) for a in range(k+1))

budgets = [(1024,), (562,562), (232,174,232), (67,48,48,67)]
ind4 = (12,10,8,10,12)
survivors = []
wins = Counter()
old_count = ties = 0
digest = sha256()
for p in range(1,171):
    for q in range(1,p+1):
        m = max(K(p+d,p)*K(q+s-d,q) for d in range(s+1))
        weights = [comb(p-1,i)*comb(q-1,4-i) for i in range(5)]
        lower = sum(cap*comb(p-1,i)*comb(q-1,k-i)
                    for k,row in enumerate(budgets) for i,cap in enumerate(row))
        old = sum(x*y for x,y in zip(ind4,weights))
        top, profile = max((sum(x*y for x,y in zip(t,weights)),t) for t in front)
        assert top <= old
        wins[profile] += 1
        upper = lower+top
        old_count += lower+old > m
        ties += upper == m
        digest.update(f"{p},{q},{top},{lower},{m}\n".encode())
        if upper > m:
            survivors.append((p,q,upper,m))

print("pairs, independent-budget survivors, clique-filter survivors, filter ties:",
      170*171//2, old_count, len(survivors), ties)
print("filter transcript SHA256:", digest.hexdigest())
print("winning profiles (ties assigned lexicographically):", sorted(wins.items()))
by_q = defaultdict(list)
for p,q,upper,m in survivors:
    by_q[q].append(p)
def runs(xs):
    ans = []
    for x in xs:
        if ans and ans[-1][1]+1 == x:
            ans[-1][1] = x
        else:
            ans.append([x,x])
    return ",".join(str(a) if a==b else f"{a}-{b}" for a,b in ans)
print("surviving p ranges by q:", " ".join(f"{q}:{runs(ps)}" for q,ps in by_q.items()))
print("largest relative gaps (upper bound, not attainment):",
      sorted(survivors, key=lambda x: Fraction(x[2],x[3]), reverse=True)[:8])
tail = sum(Fraction(c,171**d) for d,c in enumerate(
    [156,2338,19488,80928,122880],1))
print("tail bound at p=171:", tail, "< 1:", tail < 1)
```
