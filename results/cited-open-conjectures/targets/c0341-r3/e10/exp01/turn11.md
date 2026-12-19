```python
import itertools as it
import time
from collections import Counter, defaultdict

import networkx as nx

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())

# Test the six-cut sufficiency criterion beyond the <=8-component case:
# contract arbitrary connected unit components, keeping the underlying
# simple graph. Parallel prescriptions and loops are checked separately.
def invariant(H):
    triangles = nx.triangles(H)
    return tuple(sorted((H.degree(a), triangles[a],
                         tuple(sorted(H.degree(b) for b in H[a]))) for a in H))

levels = {12: [G]}
for n in (11, 10, 9):
    buckets = defaultdict(list)
    for H in levels[n+1]:
        for a,b in H.edges():
            J = nx.contracted_nodes(H,a,b,self_loops=False)
            J = nx.convert_node_labels_to_integers(J,ordering="sorted")
            bucket = buckets[invariant(J)]
            if not any(nx.is_isomorphic(J,K) for K in bucket):
                bucket.append(J)
    levels[n] = [J for bucket in buckets.values() for J in bucket]
print("simple contraction minor isomorphism classes:",
      {n:len(ls) for n,ls in levels.items()},flush=True)

words = [a for a in range(64) if a.bit_count()%2==0]
adj = [[sum(1<<j for j,y in enumerate(words) if (x^y).bit_count()==d)
        for x in words] for d in (2,4)]
ALL = (1<<32)-1
def test(H):
    n = len(H)
    triangle = max((t for t in it.combinations(H,3)
                    if all(H.has_edge(a,b) for a,b in it.combinations(t,2))),
                   key=lambda t:sum(H.degree(a) for a in t))
    order = list(triangle)
    while len(order)<n:
        order.append(max(set(H)-set(order),
                         key=lambda a:(sum(H.has_edge(a,b) for b in order),H.degree(a),-a)))
    prev = [[i for i in range(j) if H.has_edge(order[i],order[j])] for j in range(n)]
    assert all(prev[1:])
    # The first edge back at each new vertex is a spanning tree. Normalize
    # every tree sign to distance 2 by complementing vertex words.
    free = [(i,j) for j in range(1,n) for i in prev[j][1:]]
    k = len(free)
    compact = []
    for j in range(n):
        compact.append([(i,0 if i==prev[j][0] else 1<<free.index((i,j))) for i in prev[j]])
    assert compact[2]==[(0,0),(1,1)]
    labels = [0]*n
    labels[1] = words.index(3)
    tri0,tri1 = words.index(5),words.index(12)
    def extend(j,mask):
        if j==n: return True
        options = ALL
        for i,b in compact[j]:
            options &= adj[bool(mask&b)][labels[i]]
        while options:
            bit = options & -options
            options -= bit
            labels[j] = bit.bit_length()-1
            if extend(j+1,mask): return True
        return False
    count,first = 0,None
    for mask in range(1<<k):
        labels[2] = tri1 if mask&1 else tri0
        if extend(3,mask):
            assert all((words[labels[i]]^words[labels[j]]).bit_count()
                       == (4 if mask&bit else 2)
                       for j in range(1,n) for i,bit in compact[j])
            count += 1
        elif first is None:
            first = (order,free,mask)
    return 1<<k,count,first

total = Counter()
for n in (12,11,10,9):
    tested=success=0
    by_edges=Counter()
    first=None
    for H in levels[n]:
        m,a,f = test(H)
        tested+=m; success+=a; by_edges[H.number_of_edges()]+=1
        if f is not None and first is None:
            first = (sorted(tuple(sorted(e)) for e in H.edges()),f)
    total["switching classes"]+=tested
    total["six-cut certificates"]+=success
    print("vertices",n,"minors by edge count",dict(sorted(by_edges.items())),
          "signatures",tested,"exact six-cut certificates",success,
          "first nonrepresentation",first,"seconds",round(time.monotonic()-start,2),flush=True)
print("totals",dict(total),flush=True)
```
