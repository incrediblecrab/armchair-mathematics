```python
from itertools import combinations

def seed(drops, t, m):
    a = tuple(t * sum(j >= i for j in drops) for i in range(1, 6))
    b = (2*t, t, t, t, 0)
    return a, b, tuple(x+y for x, y in zip(a, (2*t-m, t, t, t, m)))

def transpose(part):
    return tuple(sum(x >= j for x in part) for j in range(1, max(part)+1))

def tableaux(a, b, c):
    a = a + (0,) * (len(c)-len(a))
    b = tuple(x for x in b if x)
    cells = [(i,j) for i in range(len(c)) for j in range(c[i], a[i], -1)]
    grid, used = {}, [0]*len(b)
    rows = [[0]*len(b) for _ in c]
    def visit(h):
        if h == len(cells):
            assert tuple(used) == b
            yield tuple(v for row in rows for v in row)
            return
        i,j = cells[h]
        for v in range(grid.get((i-1,j), -1)+1, grid.get((i,j+1), len(b)-1)+1):
            if used[v] == b[v] or (v and used[v] == used[v-1]):
                continue
            grid[i,j] = v
            used[v] += 1
            rows[i][v] += 1
            yield from visit(h+1)
            rows[i][v] -= 1
            used[v] -= 1
            del grid[i,j]
    return list(visit(0)), len(b)

def certificate(triple):
    pts, width = tableaux(*triple)
    if len(pts) != 3:
        return ("base", len(pts))
    for i,j in combinations(range(len(pts[0])), 2):
        (a,b), (c,d), (e,f) = pairs = [(r[i],r[j]) for r in pts]
        det = (c-a)*(f-b)-(e-a)*(d-b)
        if det:
            labels = [(v//width+1,v%width+1) for v in (i,j)]
            return labels, pairs, det
    return "collinear"

for m,k in ((1,3),(2,2)):
    for drops in combinations(range(1,5),k):
        triple = tuple(transpose(x) for x in seed(drops,m,m))
        print("conjugate t=m", m, drops, certificate(triple))

triple = seed((2,4),1,1)
rep = tuple(tuple(x for x in z for _ in range(2)) for z in triple)
print("paired ordinary axis q=2,t=1", certificate(rep))
```
