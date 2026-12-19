```python
from itertools import product
from math import comb, prod

base = [(0,1,2), (0,0,0), (2,2,0), (0,2,2), (2,0,2), (2,2,0), (0,0,2)]

def walk(state, path):
    for x, y, z in path:
        u, v = state
        if (u + x + y + z) % 3:
            return None
        state = ((v + y) % 3, z)
    return state

start = (0, 2)
cut = walk(start, base[:3])
assert walk(cut, base[3:]) == start
choices = [[t for t in product(range(3), repeat=3) if t[p] == 0]
           for p in range(3)]
loops = [block for block in product(*choices)
         if sum(map(sum, block)) == 9 and walk(cut, block) == cut]
print("interior state after 3 sites:", cut, "insertable 3-site loops:", loops)
block = list(loops[0])

def direct_check(m, q):
    path = base[:3] + block * (2*(m-1)) + base[3:]
    h, r = q//3, 6*m+1
    selected = [tuple(h*a for a in t) for t in path]
    assert len(selected) == r
    assert all(0 <= a <= (1 if j == i%3 else q-1)
               for i, t in enumerate(selected) for j, a in enumerate(t))
    sums = [sum(t) + selected[i-1][1] + (1+h)*selected[i-2][2]
            for i, t in enumerate(selected)]
    assert sum(map(sum, selected)) == r*q and all(c % q == 0 for c in sums)
    return sums

for m, q in [(1,9), (2,9), (3,27), (10,81)]:
    sums = direct_check(m, q)
    print("r, q, selected length, coordinate quotients:",
          len(sums), q, len(sums)*q, sorted(set(c//q for c in sums)))

# Independently count all indexed witnesses for the first object.
# Pack polynomial coefficients in base 2**width: even the total number of
# indexed subsets is only 2**119. A closed path's initial state is fixed by
# its final two sites, so taking the trace does not overcount.
r, q, b = 7, 9, 4
width = r*(2*q-1) + 1
states = list(product(range(q), repeat=2))
edges = {}
for p in range(3):
    cap = [1 if j == p else q-1 for j in range(3)]
    local = [(x, y, z, x+y+z, prod(comb(n,a) for n,a in zip(cap,(x,y,z))))
             for x,y,z in product(*(range(n+1) for n in cap))]
    for u,v in states:
        edges[p,u,v] = [(((v+y)%q, b*z%q), width*d, w)
                        for x,y,z,d,w in local if (u+d)%q == 0]

trace = 0
for s in states:
    dp = {s: 1}
    for i in range(r):
        nxt = {}
        for (u,v), poly in dp.items():
            for dest, shift, w in edges[i%3,u,v]:
                nxt[dest] = nxt.get(dest, 0) + ((poly*w) << shift)
        dp = nxt
    trace += dp.get(s, 0)
mask = (1 << width) - 1
count = (trace >> (width*r*q)) & mask
assert trace & mask == 1 and 0 < count <= comb(119,63)
print("exact indexed N_63(S) for q=9, r=7:", count)
```
