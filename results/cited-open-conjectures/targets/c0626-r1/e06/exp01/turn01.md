```python
from collections import Counter
import numpy as np

pts = [(i % 3, i // 3) for i in range(9)]
perms = []
for a, b in pts:
    for u, v in pts:
        for s, t in pts:
            if (u*t-v*s) % 3:
                perms.append(tuple((a+x*u+y*s) % 3 + 3*((b+x*v+y*t) % 3)
                                   for x, y in pts))
assert len(set(perms)) == 432
anchors = {}
for p in perms:
    anchors.setdefault((p[0], p[1]), []).append(p)

def canonical(h):
    for i in range(9):
        if h[i] != h[0]:
            continue
        for j in range(9):
            if i == j or h[j] != h[1]:
                continue
            for p in anchors[i, j]:
                if tuple(h[k] for k in p) > h:
                    return False
    return True

def generate(pre=(), left=23):
    i = len(pre)
    if i == 9:
        if left == 0 and canonical(pre):
            yield pre
        return
    cap = 8 if i == 0 else pre[0] if i == 1 else pre[1] if i <= 3 else pre[3]
    for v in range(min(left, cap), -1, -1):
        nextcap = v if i in (0, 1, 3) else cap
        if left-v <= (8-i)*nextcap:
            yield from generate(pre+(v,), left-v)

H = np.array(list(generate()), dtype=np.int16)
def orbit_size(h):
    return 432 // sum(all(h[p[i]] == h[i] for i in range(9)) for p in perms)

def number_bounded(n, total, cap):
    d = [1] + [0]*total
    for _ in range(n):
        d = [sum(d[max(0,j-cap):j+1]) for j in range(total+1)]
    return d[-1]

# Double-check the symmetry reduction by recovering the labeled census.
weights = [orbit_size(tuple(map(int,h))) for h in H]
assert sum(weights) == number_bounded(9, 23, 8)
types, labeled, const = Counter(), Counter(), Counter()
examples = {}
for start in range(0, len(H), 512):
    h = H[start:start+512]
    d = np.zeros((len(h),9,9), dtype=np.int16)
    d[:,0,0] = 1
    for j,(a,b) in enumerate(pts):
        for k in range(1,9):
            mask = h[:,j] >= k
            if not np.any(mask):
                break
            v = d[mask]
            w = v.copy()
            w[:,1:,:] += a*v[:,:-1,:]
            w[:,:,1:] += b*v[:,:,:-1]
            d[mask] = w % 3
    for k,row in enumerate(h):
        u,v,w = map(int,(d[k,7,8],d[k,8,7],d[k,8,8]))
        typ = "nonconstant" if u or v else "constant "+str(w)
        types[typ] += 1
        labeled[typ] += weights[start+k]
        htuple = tuple(map(int,row))
        support = sum(x>0 for x in htuple)
        if typ == "constant 2" and support <= 7:
            const[support] += 1
            if support not in examples or max(htuple) < max(examples[support]):
                examples[support] = htuple

print("bounded labeled histograms, affine classes:",sum(weights),len(H))
print("first seven quadruple equations, by top functional:",dict(types))
print("labeled counts:",dict(labeled))
print("constant-on-binary-label constructions passing EVERY 24-block equation, by pair support:",dict(const))
print("rebuildable examples (point index x+3y):",examples)
```
