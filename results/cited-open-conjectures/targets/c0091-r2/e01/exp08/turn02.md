```python
from collections import Counter
from math import perm

p, q = 7, 14

def roots(prefix=(), used=0):
    if len(prefix) == 6:
        a,b,r,s,t,w = prefix
        if a != b and r != t and s != w and a != t and b != w:
            yield prefix
        return
    for z in range(used+1):
        yield from roots(prefix+(z,), max(used,z+1))

# Retain every previously introduced label, even if it has left the
# frontier. Only the choice of a never-before-used label is canonicalized.
def choices(forced, left, right, used):
    if forced is not None:
        return (forced,)
    if left != right:
        return (left,right)
    return range(min(used+1,q))

prefixes = [0]*(p+1)
orbits = Counter()
root_min = {}
examples = {}

def walk(root, state, depth, used, path):
    prefixes[depth] += 1
    if depth == p:
        assert state == root
        orbits[used] += 1
        root_min[root] = min(root_min.get(root,q+1), used)
        if used not in examples:
            cols = path[-1:] + path[:-1]  # arrivals ordered 0,1,...,6
            U,V = zip(*cols)
            for i in range(p):
                nu = {U[i-1], U[(i+1)%p], V[i]}
                nv = {V[(i-2)%p], V[(i+2)%p], U[i]}
                assert len(nu) == len(nv) == 2 and U[i] not in nu and V[i] not in nv
            assert len(set(U+V)) == used
            examples[used] = U,V
        return
    a,b,r,s,t,w = state
    n = depth+1
    # Initial state stores u6,u0; v4,v5,v6,v0. Force their actual
    # labels (not just their equality pattern) as they re-enter.
    fx = root[n-6] if n >= 6 else None
    fy = root[2+n-4] if n >= 4 else None
    for x in choices(fx,a,w,used):
        if x == b or len({a,x,w}) != 2:
            continue
        ux = max(used,x+1)
        for y in choices(fy,r,a,ux):
            if y == t or x == y or len({r,y,a}) != 2:
                continue
            walk(root, (b,x,s,t,w,y), n, max(ux,y+1), path+((x,y),))

for root in roots():
    walk(root, root, 0, max(root)+1, ())

print("canonical prefixes surviving at depths 0..7:", prefixes)
print("closed walks up to palette permutation, by exact palette size:", sorted(orbits.items()))
for h in range(4,q+1):
    diagonal = sum(perm(h,max(root)+1) for root,k in root_min.items() if k <= h)
    trace = sum(count*perm(h,k) for k,count in orbits.items() if k <= h)
    print("palette, positive diagonal entries, integer trace:", h, diagonal, trace)
if examples:
    k = min(examples)
    print("minimum palette and verified (u0..u6, v0..v6):", k, *examples[k])
```
