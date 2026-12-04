```python
from itertools import product

# Search for a C7 map of the form h(i,v) = d*i + f[(v-2*i) mod 6].
# Translation and reflection of C7 let us fix f[1]=0 and f[0]=1.
def adjacent(x, y):
    return (x - y) % 7 in (1, 6)

def common_neighbors(values):
    return [x for x in range(7) if all(adjacent(x, v) for v in values)]

templates = []
for steps in product((-1, 1), repeat=4):
    f = [1, 0]
    for s in steps:
        f.append((f[-1] + s) % 7)
    if not adjacent(f[5], f[0]):
        continue
    for d in range(7):
        if not all(adjacent(f[2*j+1], d + f[(2*j-2) % 6]) for j in (1, 2)):
            continue
        for z, left, right in product(common_neighbors([f[1], d + f[4]]),
                                      common_neighbors(f[::2]),
                                      common_neighbors(f[1::2])):
            templates.append((tuple(f), d, z, left, right))

print("normalized templates (f,d,subdivision,left cap,right cap):", templates)
assert templates
f, d, z, left, right = templates[0]

def h(i, v):
    return (d*i + f[(v-2*i) % 6]) % 7

def colors(x):
    return {(x + s) % 7 for s in (0, 2, 4)}

# The phase repeats after 21 rings. Check all rim and interface edges,
# allowing either end cap at every phase, so the check covers arbitrary t.
edge_types_checked = 0
for i in range(21):
    edges = [(h(i,v), h(i,(v+1)%6)) for v in range(6)]
    for j in range(3):
        edges.extend([(d*i + left, h(i,2*j)), (d*i + right, h(i,2*j+1))])
        x, y = h(i,2*j+1), h(i+1,2*j)
        edges.extend([(x,d*i+z), (d*i+z,y)] if j == i%3 else [(x,y)])
    for x, y in edges:
        assert adjacent(x,y) and colors(x).isdisjoint(colors(y))
    edge_types_checked += len(edges)
assert all(h(21,v) == h(0,v) for v in range(6))
print("phase-edge checks passed:", edge_types_checked)

# Unit weights on the seven vertices of the first long port's facial cycle.
cycle = [h(0,1), z, h(1,0), h(1,1), h(1,2), h(0,3), h(0,2)]
assert len(set(cycle)) == 7 and all(adjacent(cycle[q-1],cycle[q]) for q in range(7))
A = max(sum(bits) for bits in product((0,1), repeat=7)
        if all(not (bits[q-1] and bits[q]) for q in range(7)))
print("7-cycle image:", cycle, "W:", 7, "A:", A, "2W-5A:", 14-5*A)
print("independent-color-class weights on this witness:",
      [sum(c in colors(x) for x in cycle) for c in range(7)])
```
