```python
from collections import Counter
from functools import cache
import networkx as nx

# Frequency-two nonagonal bipyramid: bisect all original edges and join
# the three midpoints in each original triangular face.
n = 9
N, S = 36, 37
def v(row, i):
    return 9*row + i%9
X = nx.Graph()
faces = []
for i in range(n):
    u, w, m = v(0,i), v(0,i+1), v(1,i)
    for pole, row in ((N,2),(S,3)):
        p, q = v(row,i), v(row,i+1)
        faces.extend(((u,m,p),(w,q,m),(pole,p,q),(m,q,p)))
for f in faces:
    nx.add_cycle(X, f)
E = sorted(tuple(sorted(e)) for e in X.edges())
eid = {e:i for i,e in enumerate(E)}
adj = [sum(1<<j for j in X[i]) for i in range(38)]
@cache
def mis(mask):
    if not mask:
        return 0
    ii = [i for i in range(38) if mask>>i&1]
    u = max(ii, key=lambda x:(adj[x]&mask).bit_count())
    return max(mis(mask^(1<<u)), 1+mis(mask&~((1<<u)|adj[u])))
print("host (vertices,edges,planar,alpha) =", len(X),len(E),
      nx.check_planarity(X)[0],mis((1<<38)-1))
perms = []
for shift in range(9):
    for sign in (1,-1):
        for swap in range(2):
            perm = []
            for x in range(38):
                if x>=36:
                    perm.append(36+((x-36)^swap))
                else:
                    row,i = divmod(x,9)
                    perm.append(v(row^swap if row>=2 else row,
                                  shift+sign*i-(row==1 and sign==-1)))
            assert all(X.has_edge(perm[u],perm[w]) for u,w in E)
            perms.append(perm)
ep = [[eid[tuple(sorted((p[u],p[w])))] for u,w in E] for p in perms]
cycles = {j:[] for j in (3,5,7)}
def dfs(path):
    u = path[-1]
    if len(path) in cycles and path[1]<u and X.has_edge(u,path[0]):
        cycles[len(path)].append(tuple(sorted(
            eid[tuple(sorted((a,b)))] for a,b in zip(path,path[1:]+path[:1]))))
    if len(path)<7:
        for w in X[u]:
            if w>path[0] and w not in path:
                dfs(path+[w])
for u in range(38):
    dfs([u])
print("edge orbits =", len({min(p[j] for p in ep) for j in range(len(E))}))
for j,cl in cycles.items():
    todo = set(cl)
    unmarked = marked = 0
    while todo:
        C = min(todo)
        images = [tuple(sorted(p[e] for e in C)) for p in ep]
        todo.difference_update(images)
        stab = [p for p,im in zip(ep,images) if im==C]
        unmarked += 1
        marked += len({min(p[e] for p in stab) for e in C})
    print("length, labeled cycles, cycle orbits, edge-marked cycle orbits =",
          j,len(cl),unmarked,marked)
```
