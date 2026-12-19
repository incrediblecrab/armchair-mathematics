```python
from itertools import combinations
import numpy as np

# Independent check of the paired-bad branch, without histogram compression.
# Vertex 4*a+i denotes row i, label a.
V = (1 << 20) - 1
rows = [sum(1 << (4*a+i) for a in range(5)) for i in range(4)]
cross = [(0,2),(0,3),(1,2),(1,3)]
expected_bad = {rows[0] | rows[1], rows[2] | rows[3]}
states = [s for s in range(1, V+1) if s.bit_count() in (2,4,6,8,10)]
half = np.array([s for s in states if s.bit_count() == 10], dtype=np.int32)

# The six possible patterns up to swapping within and exchanging row pairs.
for extra in [(), (0,), (0,1), (0,3), (0,1,2), (0,1,2,3)]:
    aligned = {cross[t] for t in extra}
    adj = [0]*20
    for u,v in combinations(range(20),2):
        i,j = sorted((u%4,v%4))
        if i == j or ((i,j) in cross and (u//4 != v//4 or (i,j) in aligned)):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    H = [V ^ adj[u] ^ (1 << u) for u in range(20)]
    diam = 0
    for u in range(20):
        reach = 1 << u
        d = 0
        while reach != V:
            new = reach
            t = reach
            while t:
                b = t & -t
                t ^= b
                new |= H[b.bit_length()-1]
            if new == reach:
                d = 20  # disconnected
                break
            reach = new
            d += 1
        diam = max(diam,d)
    if diam > 3:
        print("excluded aligned pairs", sorted(aligned), "H diameter", diam if diam<20 else "infinite")
        continue

    p = [0]*(V+1)
    p[0] = 1
    for s in states:
        b = s & -s
        rest = s ^ b
        t = rest & adj[b.bit_length()-1]
        total = 0
        while t:
            c = t & -t
            t ^= c
            total += p[rest ^ c]
        p[s] = total
    p = np.array(p, dtype=np.int32)
    bad = set(map(int,half[p[half] == 0]))
    assert bad == expected_bad
    eligible = half[p[V ^ half] > 0]

    reps = [(i,i+4,"within") for i in range(4)]
    reps += [(i,j+4,"unequal") for i,j in cross]
    reps += [(i,j,"equal") for i,j in sorted(aligned)]
    minima = {}
    attaining = {}
    for u,v,kind in reps:
        assert adj[u] & (1 << v)
        e = (1 << u) | (1 << v)
        sets = eligible[(eligible & e) == e]
        surviving = p[sets] - p[sets ^ e]
        a = int(np.argmin(surviving))
        s = int(sets[a])
        minima[(kind,u%4,v%4)] = int(surviving[a])
        if kind not in attaining:
            attaining[kind] = (u,v,tuple((s >> (4*j)) & 15 for j in range(5)),
                               int(p[V^s]),int(p[s]),int(p[s^e]))
    print("aligned",sorted(aligned),"degree", [adj[u].bit_count() for u in range(4)],
          "diam(H)",diam,"bad halves",len(bad),"min positive p",int(p[eligible].min()),
          "edge types lacking witness",sum(m>0 for m in minima.values()),"/",len(reps),
          "min survivors by edge kind",
          {k:min(m for (kind,_,_),m in minima.items() if kind==k) for k in attaining})
    if not extra:
        print("base attaining (u,v,5 masks,pOpp,pHalf,pReduced):",attaining)
```
