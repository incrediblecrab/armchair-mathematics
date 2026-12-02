```python
from pathlib import Path
import sys, inspect, time
from collections import Counter
from itertools import combinations
from random import Random

work = Path("/tmp/nt14_cluster_8kv8qs1_")
sys.path.insert(0, str(work))
import cluster

# Closure of a connected set stays connected: every newly uncovered vertex
# shares a triangle with the set. Grow by one neighbor and then close, so
# no nonclosed intermediate sets need to be enumerated.
src = inspect.getsource(cluster.scan)
a = src.index("        layer = ")
b = src.index('                stat[k,"closed"]', a)
src = src[:a] + '''        layers = [dict() for _ in range(limit+1)]
        def insert(U, hit):
            marked = ALL ^ hit
            closed = V ^ cover(marked)
            k = closed.bit_count()
            if k <= limit:
                layers[k][closed] = hit
        for v in range(rim):
            insert(1<<v,inc[v])
        for k in range(1,limit+1):
            layer = layers[k]
            for U,hit in layer.items():
                marked = ALL ^ hit
                assert cover(marked) == V ^ U
                if k < limit:
                    around = 0
                    for v in bits(U):
                        around |= adj[v]
                    for w in bits(around & ~U):
                        insert(U | (1<<w), hit | inc[w])
''' + src[b:]
src = src.replace("            layer = nxt", "            layer.clear()")
src = src.replace("                proper_impossible = c is None",
'''                proper_impossible = c is None
                if proper_impossible:
                    stat[h,"improper_by_deficit"] += 1''')
(work / "closedscan.py").write_text("from cluster import *\n"+src)

(work / "mesh.py").write_text(r'''
from random import Random
from collections import Counter
from itertools import combinations

def disk(seed):
    # A quadrangulated cylinder with triangular caps. In each square abcd
    # draw a path from a to c and cone each path edge to both b and d.
    # Deleting a middle-ring junction exposes several interacting fans.
    R = Random(seed)
    m, levels = 4+seed%3, 3+((seed//3)%2)
    holeside = 1
    hole = holeside*m
    n = m*levels + 2
    faces = []
    for i in range(m):
        j = (i+1)%m
        faces += [(i,j,n-2), ((levels-1)*m+i,(levels-1)*m+j,n-1)]
    params = []
    for h in range(levels-1):
        for i in range(m):
            j = (i+1)%m
            square = [h*m+i,h*m+j,(h+1)*m+j,(h+1)*m+i]
            turn = R.randrange(2)
            if hole in square and seed%4 != 0 and R.randrange(4) != 0:
                turn = 1-(square.index(hole)%2)
            a,b,c,d = square[turn:]+square[:turn]
            length = R.choice((1,2,2,3,3,4)) if hole in (b,d) else R.choice((0,1,1,2,2,3))
            params.append((turn,length))
            path = [a,*range(n,n+length),c]
            n += length
            for x,y in zip(path,path[1:]):
                faces.extend(((x,y,b),(y,x,d)))
    faces = [f for f in faces if hole not in f]
    ec = Counter(e for f in faces for e in combinations(sorted(f),2))
    boundary = {}
    for (x,y),k in ec.items():
        if k==1:
            boundary.setdefault(x,[]).append(y)
            boundary.setdefault(y,[]).append(x)
    assert all(len(t)==2 for t in boundary.values())
    start = min(boundary)
    rim = [start,min(boundary[start])]
    while True:
        t = next(v for v in boundary[rim[-1]] if v!=rim[-2])
        if t==start:
            break
        assert t not in rim
        rim.append(t)
    assert len(rim)==len(boundary)
    order = rim+sorted(set(range(n))-{hole}-set(rim))
    index = {x:i for i,x in enumerate(order)}
    F = sorted(tuple(sorted(index[x] for x in f)) for f in faces)
    return n-1,len(rim),F,(m,levels,tuple(params))
''')

from closedscan import scan
from mesh import disk
start = time.monotonic()
# Cross-check the closure enumerator against the original on the first old disk.
n,r,F,label = cluster.disk(0)
s0,h0,b0 = cluster.scan(n,r,F,6,label)
s1,h1,b1 = scan(n,r,F,6,label)
assert h0 == h1 and all(s0[k,"closed"]==s1[k,"closed"] for k in range(1,7))
print("CLOSURE_CHECK",sum(h1.values()),flush=True)
total, hist, best, orders = Counter(), Counter(), None, []
limit = 9
for seed in range(60):
    n,r,F,desc = disk(seed)
    before = time.monotonic()
    stats, h, b = scan(n,r,F,limit,("mesh",seed,desc))
    orders.append((n,r))
    total.update(stats)
    hist.update(h)
    if b and (best is None or b[0]>best[0]):
        best = b
    print("MESH",seed,n,r,sum(h.values()),
          sum(stats[k,"requires_improper_base"] for k in range(1,limit+1)),
          "sec",round(time.monotonic()-before,1),flush=True)
    if time.monotonic()-start > 185:
        break
print("RANGES",len(orders),min(n for n,r in orders),max(n for n,r in orders),
      min(r for n,r in orders),max(r for n,r in orders))
print("k closed deficient full_verified no_proper_base")
for k in range(1,limit+1):
    print(k,*(total[k,c] for c in ("closed","deficient","verified","requires_improper_base")))
print("DEFICITS",sorted(hist.items()))
print("NO_PROPER_BASE_BY_DEFICIT",[(h,total[h,"improper_by_deficit"]) for h in sorted(hist)])
print("EXAMPLE",best)
```
