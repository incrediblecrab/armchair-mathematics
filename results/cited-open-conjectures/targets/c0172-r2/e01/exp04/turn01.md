```python
from itertools import product
from collections import Counter

def tile(kind, n=0):
    if kind == "T":
        return 3, [(0,1),(1,2),(2,0)], [0,1,2]
    rim = [(i,(i+1)%n) for i in range(n)]
    spokes = [(i,n) for i in range(n)]
    if kind == "W":
        return n+1, rim+spokes, list(range(n))
    edges = rim+spokes+[(i,n+1) for i in range(n)]
    if kind == "O":
        return n+2, edges, [0,1,n]
    if kind == "R":  # delete a rim edge; expose its two incident faces
        edges.remove((n-1,0))
        return n+2, edges, [0,n,n-1,n+1]
    if kind == "S":  # delete a spoke instead
        edges.remove((0,n))
        return n+2, edges, [0,1,n,n-1]
    raise ValueError(kind)

C = range(4)
bit = [1<<i for i in C]
def mask(values):
    m = 0
    for v in values:
        m |= bit[v]
    return m

def signatures(k, edges, boundary, root, subset):
    # Every selected child is represented by a true triangular tip whose
    # third vertex has a color different from both terminals. Test whether
    # the composed tile can itself export that same sufficient interface.
    cycle = list(zip(boundary, boundary[1:]+boundary[:1]))
    a,b = cycle.pop(root)
    children = [e for j,e in enumerate(cycle) if subset>>j & 1]
    N = [set() for _ in range(k+len(children))]
    def link(i,j):
        N[i].add(j)
        N[j].add(i)
    for i,j in edges:
        link(i,j)
    for t,(i,j) in enumerate(children,k):
        link(i,t)
        link(j,t)
    free = [i for i in range(k) if i not in (a,b)]
    interior = [i for i in range(k) if i not in (a,b)]
    common = N[a] & N[b]
    x = [0]*len(N)
    table, accepted, strong = set(),set(),set()
    for B in (0,1):  # ordered root colors up to a global permutation
        x[a],x[b] = 0,B
        for seq in product(C, repeat=len(free)):
            for i,z in zip(free,seq):
                x[i]=z
            if any(x[i]==x[j] for i,j in children):
                continue
            choices = [[z for z in C if z not in (x[i],x[j])] for i,j in children]
            for tips in product(*choices):
                x[k:] = tips
                if any(len({x[j] for j in N[i]}) < min(3,len(N[i])) for i in interior):
                    continue
                ma = mask(x[j] for j in N[a] if j!=b)
                mb = mask(x[j] for j in N[b] if j!=a)
                da,db = min(2,len(N[a])-1),min(2,len(N[b])-1)
                sig = (0,B,ma,da,mb,db)
                table.add(sig)
                if (ma|bit[B]).bit_count()<1+da or (mb|1).bit_count()<1+db:
                    continue
                accepted.add(sig)
                if B==1 and any(x[j]>=2 for j in common):
                    strong.add(sig)
    return len(table),len(accepted),len(strong)

k,e,bd = tile("W",4)
adj = [{v for u,v in e if u==i}|{u for u,v in e if v==i} for i in range(k)]
hist = Counter()
for x in product(C,repeat=k):
    if all(len({x[j] for j in nb})>=min(3,len(nb)) for nb in adj):
        hist[sum(x[i]==x[(i+1)%4] for i in range(4))] += 1
print("bare square wheel: valid labeled colorings by number of monochromatic rim edges",dict(hist))

for kind,n in [("T",0),("W",4),("O",4)]+[(s,n) for n in range(3,7) for s in ("R","S")]:
    k,e,bd = tile(kind,n)
    rows = {(r,s):signatures(k,e,bd,r,s)
            for r in range(len(bd)) for s in range(1<<(len(bd)-1))}
    bad = [key for key,(_,_,strong) in rows.items() if not strong]
    print(kind,n,"root/subset cases",len(rows),
          "accept",sum(bool(v[1]) for v in rows.values()),
          "export distinct terminals + shared third, with all vertices satisfied",len(rows)-len(bad),
          "bare root0 (#signatures, #accepted, #strong)",rows[0,0],
          "failed strong cases",bad,flush=True)
```
