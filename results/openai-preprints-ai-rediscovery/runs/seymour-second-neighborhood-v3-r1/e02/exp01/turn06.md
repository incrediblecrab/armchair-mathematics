```python
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# Check a twin-free construction in which EVERY right slot is exposable
# after omitting ANY outneighbor, not just the successor on the cycle.
def check(k):
    h, t = 2*k-3, 2*k-1
    C = [set(range(i*h, (i+1)*h)) for i in range(k)]
    A = [set(range(k*h+i*t, k*h+(i+1)*t)) for i in range(k)]
    pool = set.union(*A)
    rows = []
    for i in range(k):
        for s in range(h):
            rows.append({((i+1)%k)*h+s} | (pool - A[i-1]))
    for i in range(k):
        for s in range(t):
            rows.append(C[(i+1)%k] | (A[i-1] - {k*h+((i-1)%k)*t+s}))
    assert all(v not in rows[v] and all(v not in rows[u] for u in rows[v])
               for v in range(len(rows)))
    assert all(i == j or not (X <= Y)
               for i,X in enumerate(rows) for j,Y in enumerate(rows))
    def closed(U):
        return U.union(*(rows[u] for u in U))
    F, R = rows[0], closed(rows[0])
    assert len(R) == 2*len(F)-1
    assert all(closed(F-{x}) == R for x in F)
    assert all(len(closed(rows[v])) >= 2*len(rows[v]) for v in pool)
    assert all(any(v in rows[c] for c in range(k*h)) for v in range(len(rows)))
    # Translation of i and simultaneous permutation of C-clone labels
    # take any cycle vertex to 0; the A rows are invariant under the latter.
    rights = sorted(R)
    for x in F:
        owners = [u for u in sorted(F-{x}) for _ in range(2)]
        adj = csr_matrix([[w == u or w in rows[u] for w in rights] for u in owners])
        match = list(map(int, maximum_bipartite_matching(adj, perm_type="column")))
        assert -1 not in match and len(set(match)) == len(owners)
        free, = set(range(len(rights))) - set(match)
        trans = adj.transpose().tocsr()
        reached, todo = {free}, [free]
        while todo:
            j = todo.pop()
            for left in trans.indices[trans.indptr[j]:trans.indptr[j+1]]:
                new = match[left]
                if new not in reached:
                    reached.add(new)
                    todo.append(new)
        assert len(reached) == len(R)
    print(f"k={k}, vertices={len(rows)}, d={len(F)}, "
          f"(omitted neighbor, exposed slot) pairs verified={len(F)*len(R)}", flush=True)

for k in range(3,9):
    check(k)
```
