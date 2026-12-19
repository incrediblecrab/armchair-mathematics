```python
from itertools import combinations
from collections import Counter
import networkx as nx

def adjacency(n, edges):
    a = [0] * n
    for u, v in edges:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a

def path6(a, pool):
    def extend(v, remaining, need):
        if not need:
            return True
        options = a[v] & remaining
        while options:
            w = options & -options
            options ^= w
            if extend(w.bit_length()-1, remaining ^ w, need-1):
                return True
        return False
    if pool.bit_count() < 6:
        return False
    starts = pool
    while starts:
        v = starts & -starts
        starts ^= v
        if extend(v.bit_length()-1, pool ^ v, 5):
            return True
    return False

def missing(a):
    return [(u,v) for u,v in combinations(range(len(a)),2) if not a[u] >> v & 1]

def added(a, e):
    u,v = e
    z = a.copy()
    z[u] |= 1 << v
    z[v] |= 1 << u
    return z

# Compute sat(10,P6) directly. With <=8 edges, a 10-vertex graph has
# at least two tree components (each nontree component has >=v edges).
# Every component must itself pass all its internal nonedge tests.
for h in range(1,11):
    trees = [nx.empty_graph(1)] if h == 1 else nx.nonisomorphic_trees(h)
    total = free = saturated = 0
    for t in trees:
        total += 1
        a = adjacency(h, t.edges())
        pool = (1 << h)-1
        if not path6(a,pool):
            free += 1
            if all(path6(added(a,e),pool) for e in missing(a)):
                saturated += 1
    print("tree order, total, P6-free, internally saturated:", h,total,free,saturated)
    if 3 <= h < 10:
        assert saturated == 0
# Thus the two tree components would each have order <=2. Joining them
# cannot create P6. The explicit test below supplies the 9-edge upper bound.

def core_join_test(a):
    pool = (1 << len(a))-1
    for c in combinations(range(len(a)),4):
        if any(not a[u] >> v & 1 for u,v in combinations(c,2)):
            continue
        common = pool
        for u in c:
            common &= a[u]
        if path6(a,common):
            return True
    return False

tree = [(0,i) for i in (1,2,3)] + [(i,2*i+j) for i in (1,2,3) for j in (2,3)]
a = adjacency(10,tree)
assert not path6(a,1023) and all(path6(added(a,e),1023) for e in missing(a))
print("sat(10,P6) = 9; witness tree edges:",tree)

# Independent full-clique and simple-path check, with no center restriction.
control = adjacency(14, [e for e in combinations(range(14),2) if e[0] < 4]
                    + [(4+u,4+v) for u,v in tree])
F = {(0,2),(0,3),(1,2),(1,3)}
parent = [0,0,1,1,2,3]
near = adjacency(14, [e for e in combinations(range(8),2) if e not in F]
                 + [(u,8+i) for i,p in enumerate(parent) for u in [p,4,5,6,7]])
for name, a in [("55-edge positive control",control),("54-edge near miss",near)]:
    ee = missing(a)
    bad = [e for e in ee if not core_join_test(added(a,e))]
    print(name, "edges",sum(x.bit_count() for x in a)//2,
          "base contains join",core_join_test(a),"successful additions",len(ee)-len(bad),
          "of",len(ee),"failed",bad)
    assert not core_join_test(a)
    assert len(bad) == (0 if a is control else 9)
```
