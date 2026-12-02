```python
from collections import Counter

# Test a two-run witness suggested by the unrestricted lobe spectra.
# Vertex order in each column is a,b,x,y,z; +1 is black.
def lobe(s, n):
    assert s >= 2 and s % 2 == 0 and n % 2 == 1 and n > 2*s
    r = 2*((n+1)//4)
    assert min(r, n-r) >= s and 2+r < n
    p = [1 if 2 <= i < 2+r else -1 for i in range(n)]
    def v(i, t):
        return 5*(i % n) + t
    c, edges = [], []
    for i in range(n):
        c.extend((-p[i], -p[(i+1) % n], p[i], p[i], p[i]))
        edges.extend((v(i, 0), v(i, t)) for t in (2, 3, 4))
        edges.extend((v(i, 1), v(j, t)) for j, t in
                     ((i, 2), (i+1, 3), (i+2, 4)))
        edges.append((v(i, 2), v(i+s, 3)))
        if i % 2:
            edges.append((v(i, 4), v(i+1, 4)))
    return c, edges

def inspect(c, edges):
    deg, same = [0]*len(c), [0]*len(c)
    assert len({(min(u,v), max(u,v)) for u,v in edges}) == len(edges)
    for u, v in edges:
        assert 0 <= u < len(c) and 0 <= v < len(c) and u != v
        deg[u] += 1
        deg[v] += 1
        if c[u] == c[v]:
            same[u] += 1
            same[v] += 1
    return deg, same

weights = Counter()
for s in range(2, 33, 2):
    for n in range(2*s+1, 130, 2):
        c, edges = lobe(s, n)
        deg, same = inspect(c, edges)
        assert deg == [3]*4 + [2] + [3]*(5*n-5)
        assert max(same) == 1 and same[4] == 0  # either external pin works
        assert sum(c) == (-1 if n % 4 == 1 else 1)
        assert sum(same)//2 == (3*n+3)//2 - 2*s
        weights[sum(c)] += 1
print("two-run lobe witnesses: (s,n) counts by signed weight", sorted(weights.items()))

def whole(s, ns, wants):
    planted = wants is None
    c = [-1,-1,1,1,1] if planted else [1,1,-1,-1,-1]
    edges = [(h,q) for h in (0,1) for q in (2,3,4)]
    for j, n in enumerate(ns):
        lc, le = lobe(s, n)
        off = len(c)
        edges.extend((off+u, off+v) for u,v in le)
        edges.append((2+j, off+4))
        if planted:
            c.extend([-1,-1,1,1,1]*n)
        else:
            sign = wants[j]*sum(lc)
            c.extend(sign*x for x in lc)
    deg, same = inspect(c, edges)
    assert set(deg) == {3} and max(same) <= 1
    assert sum(c) == (len(c)//5 if planted else sum(wants)-1)
    pairs = sum(same)//2
    return sum(c), c.count(1), c.count(-1), len(c)-2*pairs, pairs

print("full graph rows: (D, black, white, singleton components, pair components)")
for s, ns in ((2,(5,5,5)), (2,(5,7,9)), (32,(65,67,129))):
    rows = [whole(s, ns, w) for w in ((1,-1,-1), (1,1,-1), (1,1,1), None)]
    print("s =", s, "lengths =", ns, "targets -2,0,2 then planted:", rows)
```
