```python
from itertools import product, combinations_with_replacement
from collections import Counter
import networkx as nx
import sympy as sp

# Vertices 0..3 form the seam. Per cap, (a,b,y,c,d,z) correspond
# to ring positions ((1,1),(1,2),(2,1),(2,2),(2,3),(1,3)).
E = [(j, (j+1)%4) for j in range(4)]
faces = []
swaps = []
labels = [0,1,0,1]
for i in range(2):
    w, x = i, i+2
    a,b,y,c,d,z = range(4+6*i, 10+6*i)
    E += [(x,a),(x,b),(y,a),(y,b),(a,b),
          (y,c),(y,d),(z,c),(z,d),(c,d),(z,w)]
    faces += [[x,a,b],[y,a,b],[y,c,d],[z,c,d],
              [x,a,y,c,z,w,(i+1)%4],[x,b,y,d,z,w,(i+3)%4]]
    swaps += [([x,a,y],[x,b,y]), ([y,c,z],[y,d,z])]
    labels += [(i+j)%5 for j in (1,1,2,3,3,4)]

G = nx.Graph(E)
idx = {frozenset(e):j for j,e in enumerate(E)}
def row(path, closed=False):
    r = [0]*len(E)
    for u,v in zip(path, path[1:] + (path[:1] if closed else [])):
        r[idx[frozenset((u,v))]] += 1
    return tuple(r)
F = [row(f,True) for f in faces]
D = [tuple(x-y for x,y in zip(row(p),row(q))) for p,q in swaps]
assert nx.check_planarity(G)[0] and set(map(sum,zip(*F))) == {2}

# Enumerate simple core cycles without using a cycle basis.
cycles = []
def dfs(start,path):
    for v in G[path[-1]]:
        if v == start and len(path)>=3 and path[1]<path[-1]:
            cycles.append(row(path,True))
        elif v>start and v not in path:
            dfs(start,path+[v])
for start in sorted(G):
    dfs(start,[start])
odd = [r for r in cycles if sum(r)%2]
assert all(f in odd for f in F)
for d in D:
    # Each sign is odd-cycle row minus an actual face row. Thus all
    # shortest-face admissible lengths obey d.L=0, without assuming symmetry.
    for sign in (-1,1):
        assert any(tuple(x+sign*y for x,y in zip(f,d)) in odd for f in F)

def lengths(k,u,v,caps):
    h = 2*k+3
    L = [1+2*u,1+2*v]*2
    for P,Q,T,U,R in caps:
        assert u+v+P+Q+T+U+R == k-2
        p,q,t,b,r = [1+2*j for j in (P,Q,T,U,R)]
        L += [p,q,q,p,h-p-q,t,b,b,t,h-t-b,r]
    return tuple(L)
zero = (0,)*5
unit = [tuple(int(j==i) for j in range(5)) for i in range(5)]
base = lengths(2,0,0,[zero,zero])
types = [(1,0,[zero,zero]),(0,1,[zero,zero])]
types += [(0,0,[a,b]) for a,b in product(unit,repeat=2)]
directions = [tuple((a-b)//2 for a,b in zip(lengths(3,*v),base)) for v in types]
assert len(set(directions))==27 and set(sum(directions,()))=={0,1}
dot = lambda a,b: sum(x*y for x,y in zip(a,b))
print("core V,E, all/odd cycles, faces, ranks(face,face+swaps):",
      len(G),len(E),len(cycles),len(odd),len(F),sp.Matrix(F).rank(),sp.Matrix(F+D).rank())
print("base min odd length:",min(dot(c,base) for c in odd))
print("minimum odd-cycle hits per direction:",
      dict(Counter(min(dot(c,d) for c in odd) for d in directions)))
assert all(dot(f,base)==7 for f in F)
assert all(dot(f,d)==1 for f in F for d in directions)

# A mass-one core subset for each palette color. Each new pair of
# complementary subsets adds one to all marginals, and zero overlap
# on every chain whose length has not increased.
base_masks = [sum(1<<j for j,l in enumerate(labels) if (h-l)%5 in (0,2))
              for h in range(5)]
full = (1<<16)-1
new_masks = []
for d in directions:
    B = nx.Graph()
    B.add_nodes_from(G)
    B.add_edges_from(e for e,delta in zip(E,d) if not delta)
    part = nx.bipartite.color(B)
    m = sum(1<<j for j in B if part[j])
    new_masks.append((m,full^m))

def stats(masks):
    return ([sum((m>>j)&1 for m in masks) for j in range(16)],
            [sum(((m>>a)&(m>>b))&1 for m in masks) for a,b in E])
marg,z0 = stats(base_masks)
assert marg==[2]*16 and all(2*z<=l-1 for z,l in zip(z0,base))
over = []
for d,ms in zip(directions,new_masks):
    marg,z = stats(ms)
    assert marg==[1]*16 and all(a<=b for a,b in zip(z,d))
    over.append(z)
print("base color masks (hex):",*[f"{m:04x}" for m in base_masks])
print("direction color masks (hex; second is complement):",
      *[f"{a:04x}" for a,b in new_masks])

def comps(n,t):
    if t==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in comps(n-i,t-1):
                yield (i,)+rest

for k in (5,4,6,2,3):
    n = k-2
    count,extremes = 0,set()
    for u in range(n+1):
        for v in range(n-u+1):
            cs = list(comps(n-u-v,5))
            for a,b in product(cs,repeat=2):
                L = lengths(k,u,v,(a,b))
                ia = [i for i in range(5) for _ in range(a[i])]
                ib = [i for i in range(5) for _ in range(b[i])]
                ds = [0]*u+[1]*v+[2+5*i+j for i,j in zip(ia,ib)]
                assert len(ds)==n
                for j,l in enumerate(L):
                    assert l == base[j]+2*sum(directions[i][j] for i in ds)
                    assert 2*(z0[j]+sum(over[i][j] for i in ds)) <= l-1
                count += 1
                if len(set(ds))<=1:
                    extremes.add(L)
    assert all(min(dot(c,L) for c in odd)==2*k+3 for L in extremes)
    print("k, labeled integer candidates, hull vertices, exact coloring:",
          k,count,len(extremes),(2*k+1,k))
control = lengths(5,0,0,[(0,0,0,0,3)]*2)
print("control expanded V,E, odd girth:",
      len(G)+sum(l-1 for l in control),sum(control),min(dot(c,control) for c in odd))
```
