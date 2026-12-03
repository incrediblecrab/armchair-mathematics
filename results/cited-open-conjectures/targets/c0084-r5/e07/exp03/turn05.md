```python
from collections import Counter, defaultdict
import numpy as np

I = np.eye(8, dtype=np.int32)
A = 2*I.copy()
for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
J = (1,2,3,4,5,6)
roots = list(map(tuple,I)); seen = set(roots)
for r in roots:
    for k,c in enumerate(A@r):
        if c<0:
            s = tuple(r-c*I[k])
            if s not in seen:
                roots.append(s); seen.add(s)
R = np.array(roots); B = R@A
def act(v,r): return v-(v@r)*(A@r)
def fold(v,K=range(8)):
    v = v.copy(); word = []
    while True:
        k = next((k for k in K if v[k]<0),None)
        if k is None: return tuple(v),word
        word.append(k); v -= v[k]*A[k]
def apply(v,ks):
    for k in ks: v = v-v[k]*A[k]
    return v
def lifts(v):
    dom,ks = fold(v)
    assert dom==lam
    return apply(np.ones(8,dtype=np.int32),reversed(ks)),len(ks)
def orbit(v):
    h = {}
    for a,r in enumerate(R):
        y = act(v,r)
        if not np.array_equal(y,v):
            k = tuple(y); assert k not in h
            h[k] = a
    return h
f0,g0 = I[0],I[7]
lam = tuple(f0+g0)
F,G = orbit(f0),orbit(g0)
def defect(f,g):
    if f==tuple(f0) or g==tuple(g0): return -1
    return 2-len({e for e in (F.get(f),G.get(g)) if e is not None})
zeros = []
for f,a in F.items():
    for g,b in G.items():
        if a==b: continue
        v = np.add(f,g)
        dom,ks = fold(v)
        if dom!=lam: continue
        assert tuple(apply(np.array(f),ks))==tuple(f0)
        assert tuple(apply(np.array(g),ks))==tuple(g0)
        zeros.append((np.array(f),np.array(g),v))
assert len(zeros)==600
sizes = Counter(); edges = defaultdict(set); rows = defaultdict(Counter)
root_profiles = defaultdict(Counter); heights = defaultdict(Counter)
for f,g,v in zeros:
    h = fold(v,J)[0]
    sizes[h] += 1
    p,l = lifts(v)
    pos = []; elig = []
    for a in np.flatnonzero(R@v<0):
        r = R[a]; f1,g1 = act(f,r),act(g,r)
        d = defect(tuple(f1),tuple(g1))
        if d<0: continue
        if d==0:
            edges[h].add(fold(f1+g1,J)[0])
            continue
        edges[h].add("P"); pos.append(a)
        p1,l1 = lifts(f1+g1)
        if np.array_equal(act(p,r),p1):
            elig.append((a,l-l1))
    if pos:
        assert elig
        rows[h][(len(pos),len(elig),sum(k==1 for a,k in elig),
                 sum(R[a].sum()==1 for a,k in elig))] += 1
        root_profiles[h][tuple(sorted((int(r),int(k)) for a,k in elig
                                      for r in [R[a].sum()]))] += 1
        lo = min(R[a].sum() for a in pos)
        heights[h][(int(lo),sum(R[a].sum()==lo for a in pos),
                   sum(R[a].sum()==lo for a,k in elig))] += 1
ids = {h:i for i,h in enumerate(sorted(sizes),1)}
ids["P"] = 0
reach = {"P"}
while True:
    add = {h for h in sizes if edges[h]&reach}-reach
    if not add: break
    reach |= add
print("E8 zero double cosets: size, possible target classes (0=positive), reaches positive")
for h in sorted(sizes):
    print(ids[h],sizes[h],sorted(ids[t] for t in edges[h]),h in reach)
    if h in reach:
        print(" J-dominant flag (Dynkin coordinates)",tuple(map(int,h)))
        print(" (positive up, positive eligible, eligible positive covers, eligible positive simple):",
              dict(rows[h]))
        print(" eligible label (height,gap) multisets:",dict(root_profiles[h]))
        print(" (min positive-up height, count at min, eligible at min):",dict(heights[h]))
assert sum(sizes[h] for h in reach-{"P"})==24
```
