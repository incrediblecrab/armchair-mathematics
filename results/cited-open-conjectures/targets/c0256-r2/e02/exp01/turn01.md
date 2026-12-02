```python
from collections import Counter
import networkx as nx

L = 8
W = 2*L-1
def words(n):
    return [x for x in range(1 << n) if not (x & (x >> 1) & (x >> 2))]
def T(x,d):
    return x & (x >> d)
def sums(a,b):
    v = 0
    while a:
        bit = a & -a
        v |= b << (bit.bit_length()-1)
        a -= bit
    return v

heavy_pairs = set()
for a in words(L):
    for b in words(L):
        if a <= b and a.bit_count()+b.bit_count() >= 11:
            heavy_pairs.add(tuple(sums(T(a,d), T(b,d)) for d in (1,2)))
# For any fixed window origin k in S, average the occupancies of the
# H-windows at i and k-i over all i. The average exceeds 10.
good = []
for s in words(W):
    p,q = T(s,1), T(s,2)
    if any(not (p & f or q & g) for f,g in heavy_pairs):
        good.append(s)
G = nx.DiGraph()
mask = (1 << (W-1))-1
for s in good:
    G.add_edge(s & mask, s >> 1, bit=s >> (W-1))
components = [c for c in nx.strongly_connected_components(G)
              if len(c)>1 or any(G.has_edge(x,x) for x in c)]
print("window length, heavy profiles, legal words, cyclic component sizes:",
      W,len(heavy_pairs),len(good),sorted(map(len,components),reverse=True)[:20])
for c in sorted(components,key=len,reverse=True)[:5]:
    Q=G.subgraph(c)
    print("component size, period, max window weight:",
          len(c),nx.is_aperiodic(Q),max(x.bit_count() for x in c))
    print("defect substrings:",
          [u for u in ('00','010','0110110110') if any(u in format(x,'014b') for x in c)])
```

