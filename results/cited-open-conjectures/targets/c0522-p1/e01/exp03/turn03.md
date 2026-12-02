```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx

c = (2, 3, 4, 4, 5, 6)
I = range(6)
pairs = tuple(combinations(I, 2))
halves = [s for s in product(*(range(x+1) for x in c)) if sum(s) == 12]
def comp(s):
    return tuple(a-b for a, b in zip(c, s))

# Independent matching test: enumerate multisets of six class pairs.
# A multiset is realizable iff its endpoint counts equal the occupancy.
def matchings(Q, flags):
    types = [e for e in pairs if e not in Q] + [(i,i) for i in I if i not in flags]
    ans = {}
    for M in combinations_with_replacement(types, 6):
        s = [0]*6
        for i,j in M:
            s[i] += 1
            s[j] += 1
        s = tuple(s)
        if all(a <= b for a,b in zip(s,c)):
            cost = len(set(M))
            if s not in ans or cost < ans[s][0]:
                ans[s] = cost, M
    return ans

# Tutte barrier in the largest G being rejected. Return the deleted
# class counts and the orders of the remaining odd components.
def barrier(Q, flags, s):
    for t in sorted(product(*(range(a+1) for a in s)), key=sum):
        r = tuple(a-b for a,b in zip(s,t))
        K = nx.Graph()
        K.add_nodes_from(i for i in I if r[i])
        K.add_edges_from((i,j) for i,j in pairs if r[i] and r[j] and (i,j) not in Q)
        orders = []
        for C in nx.connected_components(K):
            i = min(C)
            if len(C) == 1 and i in flags:
                orders.extend([1]*r[i])
            else:
                orders.append(sum(r[j] for j in C))
        odd = sorted(a for a in orders if a%2)
        if len(odd) > sum(t):
            return t, odd
    raise AssertionError("unmatchable half without a Tutte barrier")

swap = (0,1,3,2,4,5)
totals = Counter()
for Q in combinations(pairs, 6):
    image = tuple(sorted(tuple(sorted((swap[i],swap[j]))) for i,j in Q))
    if image < Q:
        continue
    L = nx.Graph()
    L.add_nodes_from(I)
    L.add_edges_from(Q)
    ext = [sum(c[j] for j in L[i]) for i in I]
    if not nx.is_connected(L) or max(ext)>9:
        continue
    optional = tuple(i for i in I if ext[i]+c[i]-1 <= 9)
    flags = [f for k in range(len(optional)+1) for f in combinations(optional,k)]
    maps = {f: matchings(Q,f) for f in flags}
    orbit = 1 + (image != Q)
    for f, m in maps.items():
        failures = sum(s not in m and comp(s) in m for s in halves)
        totals[failures] += orbit
    def failures_for(lo, hi):
        # lo has the fewest G-edges, hi the most.
        return [s for s in halves if s not in maps[hi] and comp(s) in maps[lo]]
    common = failures_for(optional, ())
    jobs = [(optional, (), common)] if common else [(f,f,failures_for(f,f)) for f in flags]
    print("Q", " ".join(f"{i}{j}" for i,j in Q), "orbit", orbit, "optional H cliques", optional)
    for lo,hi,bad in jobs:
        assert bad
        options = []
        for s in bad:
            t, odd = barrier(Q, hi, s)
            cost,M = maps[lo][comp(s)]
            split = sum(0 < a < b for a,b in zip(s,c))
            options.append(((sum(t),split,cost,sum(a>0 for a in s),s),s,t,odd,M))
        _,s,t,odd,M = min(options)
        print("  flags", "all" if common else lo, "S", s, "delete", t,
              "odd orders", odd, "outside class pairs",
              dict(Counter(f"{i}{j}" for i,j in M)))
print("number of failing half occupancies -> number of labeled flagged cases:", sorted(totals.items()))
print("total cases", sum(totals.values()), "cases without a failure", totals[0])
```
