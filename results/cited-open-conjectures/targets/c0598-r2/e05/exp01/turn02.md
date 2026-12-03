```python
from itertools import combinations

def edge(u, v):
    return min(u, v), max(u, v)

def inspect(m, j):
    n = 2*m
    Q = {edge(i, (i+1) % m) for i in range(m)}
    Q |= {(i, m+i) for i in range(m)}
    Q |= {edge(m+i, m+(i+j) % m) for i in range(m)}
    B = set(combinations(range(n), 2)) - Q
    nbr = [{v for v in range(n) if edge(u, v) in Q} for u in range(n)]
    if any(edge(a, b) in Q for ns in nbr for a, b in combinations(ns, 2)):
        return

    # Use all edge columns: the cycle-space dimension accounts for switching.
    col = {e: 1 << i for i, e in enumerate(sorted(B))}
    h = len(B) - n + 1
    piv = {}
    def insert(c):
        r = 0
        for u, v in zip(c, c[1:] + c[:1]):
            r ^= col[edge(u, v)]
        while r:
            p = r.bit_length() - 1
            if p not in piv:
                piv[p] = r
                break
            r ^= piv[p]

    # The diagonals of each induced base square form an induced 2K2 in Q.
    for (a, b), (c, d) in combinations(sorted(Q), 2):
        if all(edge(u, v) in B for u in (a, b) for v in (c, d)):
            insert((a, c, b, d))
    r4 = len(piv)
    insert(tuple(sorted(nbr[0])))
    r4_one = len(piv)
    for ns in nbr[1:]:
        insert(tuple(sorted(ns)))
    r4_all = len(piv)

    pentagon = None
    for vs in combinations(range(n), 5):
        ns = {u: [v for v in vs if edge(u, v) in B] for u in vs}
        if all(len(ns[u]) == 2 for u in vs):
            c = [vs[0], min(ns[vs[0]])]
            while len(c) < 5:
                c.append(next(v for v in ns[c[-1]] if v != c[-2]))
            assert c[0] in ns[c[-1]] and len(set(c)) == 5
            pentagon = tuple(c)
            break

    # Check one path formula directly in the all-ones signing.
    p = [(0,0), (2,1), (m-2,0), (0,1), (2,0), (m-1,1)]
    induced_edges = [(i,k) for i,k in combinations(range(6), 2)
                     if p[i][1] != p[k][1] and edge(p[i][0],p[k][0]) in B]
    assert len(set(p)) == 6 and induced_edges == [(i,i+1) for i in range(5)]
    print((m,j), "cycle dimension", h, "rank: squares / +triangle at a0 / +all triangles",
          (r4,r4_one,r4_all), "first induced C5", pentagon, "all-ones P6 verified")

for m in (6,7,8):
    for j in range(1,(m+1)//2):
        inspect(m,j)
```
