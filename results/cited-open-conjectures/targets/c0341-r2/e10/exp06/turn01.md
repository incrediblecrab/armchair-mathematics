```python
from itertools import combinations
from collections import Counter
import numpy as np

# Sheet permutations. Fix a primal spanning tree by making the Hamilton rim
# minus (1,2) identity. The complementary edges form a path in the dual.
P = np.array([(0,1,2), (1,0,2), (0,2,1), (2,1,0), (1,2,0), (2,0,1)])
inv = np.array([0,1,2,3,5,4], dtype=np.uint8)
img = np.array([[sum(1 << int(p[s]) for s in range(3) if m >> s & 1)
                 for m in range(8)] for p in P], dtype=np.uint8)
pc = np.array([i.bit_count() for i in range(64)], dtype=np.int16)
M = np.arange(64, dtype=np.uint8)
A, B = M % 8, M // 8
def darts(f):
    return list(zip(f, f[1:] + f[:1]))

def experiment(t):
    n = 3*t+5
    def page(p):
        f = [list(range(p-1,p+4))]
        for i in range(1,t):
            l,r = p-i,p+2*i+1
            f.append([l-1,l,r,r+1,r+2])
        f.append(list(range(p+2*t+1,p+2*t+6)))
        return [[v%n for v in x] for x in f]
    faces = page(0)[::-1] + [f[::-1] for f in page(1)]
    F = len(faces)
    fd = [darts(f) for f in faces]
    ds = [d for ring in fd for d in ring]
    assert len(set(ds)) == len(ds) and all((v,u) in set(ds) for u,v in ds)
    assert n-len(ds)//2+F == 2
    link = [{} for _ in range(n)]
    for f in faces:
        for i,u in enumerate(f):
            link[u][f[i-1]] = f[(i+1)%5]
    for rot in link:
        start = next(iter(rot))
        seen, v = set(), start
        while v not in seen:
            seen.add(v)
            v = rot[v]
        assert seen == set(rot) and v == start

    edgecol = {}
    for j in range(F-1):
        shared = [(u,v) for u,v in fd[j] if (v,u) in fd[j+1]]
        if j == t:
            shared = [(u,v) for u,v in shared if {u,v} == {1,2}]
        (u,v), = shared
        edgecol[u,v] = j,False
        edgecol[v,u] = j,True
    tree = {tuple(sorted((u,v))) for u,v in ds if (u,v) not in edgecol}
    assert tree == {tuple(sorted((u,(u+1)%n))) for u in range(n)}-{(1,2)}

    # For sorted branch faces a<b<c<d, the edge labels on the three
    # intervening intervals are (transposition, even, transposition).
    # At ordinary faces consecutive labels agree. Up to global conjugacy,
    # these four triples exhaust the connected cases, including all
    # disjoint-path constructions whether or not the paths are shortest.
    triples = [(1,0,2),(1,4,1),(1,4,2),(1,4,3)]
    cases = [(ends,kind) for ends in combinations(range(F),4) for kind in range(4)]
    K = len(cases)
    labels = np.zeros((K,F), dtype=np.uint8)
    branch = np.zeros((K,F), dtype=bool)
    for k,((a,b,c,d),kind) in enumerate(cases):
        x,y,z = triples[kind]
        labels[k,a:b], labels[k,b:c], labels[k,c:d] = x,y,z
        branch[k,[a,b,c,d]] = True
    for triple in triples:
        reached = {0}
        for _ in range(3):
            reached |= {int(P[g,s]) for s in reached for g in triple}
        assert len(reached) == 3

    def perm(u,v):
        j,back = edgecol.get((u%n,v%n),(F-1,False))
        x = labels[:,j]
        return inv[x] if back else x

    # Trace all lifted facial walks. The rotation at each lift of u is
    # the verified base rotation at u. The spanning-tree gauge and
    # transitivity above guarantee connectedness.
    for j,ring in enumerate(fd):
        end = np.broadcast_to(np.arange(3),(K,3))
        for u,v in ring:
            end = P[perm(u,v)[:,None],end]
        fixed = (end == np.arange(3)).sum(axis=1)
        assert np.all(fixed == np.where(branch[:,j],1,3))
    assert 3*n-3*len(ds)//2+(3*F-4) == 2 and 3*F-8 == 6*t-2

    # Exact independent-set DP. A,B are the chosen three-sheet masks
    # at the two boundary vertices. A cap is three disjoint 3-edge paths.
    rows = np.arange(K)[:,None]
    def move(u,v,m):
        return img[perm(u,v)[:,None],m]
    def cap(s,m,h):
        for i in range(3):
            m = move(s+i,s+i+1,m)
        return 3-pc[m & h]
    def subset_max(dp,bits):
        z = dp.copy()
        for bit in bits:
            high = M[(M & (1<<bit)) != 0]
            z[:,high] = np.maximum(z[:,high],z[:,high ^ (1<<bit)])
        return z

    dp = pc[M]+cap(0,A,B)
    for i in range(1,t+1):
        l,r,h,z = 1-i,2*i+1,-i,2*i+2
        # The square is K_{2,2} between old (l,r) and new (h,z).
        ok_l = 7 ^ (move(h,l,A) | move(z,l,B))
        ok_r = 7 ^ (move(h,r,A) | move(z,r,B))
        best = subset_max(dp,range(6))
        dp = pc[M] + best[rows,ok_l+8*ok_r]
        if i < t:
            best = subset_max(dp,range(3,6))
            dp = pc[B] + best[rows,A+8*(7 ^ move(z+1,z,B))]
    alpha = (dp+cap(2*t+2,B,A)).max(axis=1)
    delta = alpha-3*(t+2)
    assert delta.min() >= 0
    survivors = np.flatnonzero(delta == 0)
    print("t",t,"sphere covers",K,"delta histogram",dict(sorted(Counter(map(int,delta)).items())),
          "first delta=0 cases", [cases[k] for k in survivors[:4]], flush=True)

for t in range(2,9):
    experiment(t)
```
