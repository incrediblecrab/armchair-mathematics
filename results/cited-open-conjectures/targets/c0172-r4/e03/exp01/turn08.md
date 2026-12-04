```python
from functools import lru_cache
from collections import Counter
from time import monotonic

# Treat an unbounded family of irreducible sphere atoms: the bipyramid
# on a cycle. Deleting a pole gives the wheel already tested. Deleting a
# rim vertex gives a bipyramid on a path. A face-rooted atom retains the
# cycle and must support an arbitrary prescribed rainbow outer triangle.
start = monotonic()

def bit(mask, i):
    return (mask >> i) & 1

@lru_cache(None)
def cycle_colors(k, active):
    # Both poles have color 0. Active edges must be bichromatic; at an
    # untouched vertex its two rim neighbors must differ. Edge 01 must
    # also be bichromatic, but its endpoints are NOT thereby touched.
    adj = [set() for _ in range(k)]
    def edge(a,b):
        a,b = a%k,b%k
        assert a != b
        adj[a].add(b)
        adj[b].add(a)
    for i in range(k):
        if bit(active,i):
            edge(i,i+1)
        if not (bit(active,(i-1)%k) or bit(active,i)):
            edge(i-1,i+1)
    assert max(map(len,adj)) <= 2
    edge(0,1)
    # Adding one edge to a graph of maximum degree two leaves it
    # 2-degenerate: at most two vertices can have degree three.
    alive = set(range(k))
    order = []
    while alive:
        v = next(v for v in sorted(alive) if len(alive & adj[v]) <= 2)
        alive.remove(v)
        order.append(v)
    c = [0]*k
    for v in reversed(order):
        c[v] = min({1,2,3}-{c[w] for w in adj[v]})
    for new in sorted({1,2,3}-set(c)):
        v = next(v for v in range(k) if c.count(c[v]) > 1)
        c[v] = new
    assert len(set(c)) == 3 and all(c[v] != c[w] for v in range(k) for w in adj[v])
    rename = {c[0]:1,c[1]:2,6-c[0]-c[1]:3}
    return tuple(rename[a] for a in c)

def verify(C,F,marks,children=()):
    # Build the actual expanded graph. A non-bare edge child is realized
    # by a triangle; its new corner avoids both endpoint colors and the
    # color of the parent's corner opposite the attachment edge.
    C = list(C)
    N = [set() for _ in C]
    def edge(a,b):
        N[a].add(b)
        N[b].add(a)
    def insert(neighbors,col):
        w = len(C)
        C.append(col)
        N.append(set())
        for v in neighbors:
            edge(v,w)
    for i,(a,b,c) in enumerate(F):
        edge(a,b)
        edge(b,c)
        edge(c,a)
        if bit(marks,i):
            S = {C[a],C[b],C[c]}
            assert len(S) == 3
            insert((a,b,c),6-sum(S))
    for a,b,z in children:
        S = {C[a],C[b],C[z]}
        assert len(S) == 3
        insert((a,b),6-sum(S))
    assert all(len({C[w] for w in q}) >= min(3,len(q)) for q in N)
    return len(N)

patch = Counter()
path = Counter()
max_order = 0
for k in range(3,9):
    # Vertices 0,1 are poles; rim vertices are numbered 2,...,k+1.
    F = [(pole,2+i,2+(i+1)%k) for pole in (0,1) for i in range(k)]
    for M in range(0,1<<(2*k),2):  # face (0,2,3) is the outside
        active = ((1<<k)-1) & (M | (M>>k))
        C = (0,0)+cycle_colors(k,active)
        assert tuple(C[v] for v in F[0]) == (0,1,2)
        max_order = max(max_order,verify(C,F[1:],M>>1))
        patch[k] += 1

    # k now counts path vertices. The optional incoming root is edge
    # (0,2); the other three choices are equivalent by path reversal and
    # pole exchange. Children and marks are independent at every edge.
    p = k-1
    F = [(pole,2+i,3+i) for pole in (0,1) for i in range(p)]
    E = [(0,2,3),(1,2,3),(0,k+1,k),(1,k+1,k)]
    for M in range(1<<(2*p)):
        for A in range(16):
            kids = [e for j,e in enumerate(E) if bit(A,j)]
            touched = [bool(((M>>(s*p)) & ((1<<p)-1)) or
                            any(v==s for v,w,z in kids)) for s in (0,1)]
            C = [0,3]+[1+i%2 for i in range(k)]
            if not all(touched):
                # Give both poles three rim colors without spoiling a
                # required rainbow face: use the color of an untouched pole.
                C[-1] = C[touched.index(False)]
            assert (C[0],C[2],C[3]) == (0,1,2)
            max_order = max(max_order,verify(C,F,M,kids))
            path[k,"unrooted"] += 1
            if not bit(A,0):
                # Excluded parent color is 3. Each endpoint sees the
                # other endpoint and opposite corner, neither colored 3.
                assert len({C[2],C[3]}-{3}) == len({C[0],C[3]}-{3}) == 2
                path[k,"one fixed root"] += 1
    print("rim/path length",k,"patch markings",patch[k],"unrooted path choices",
          path[k,"unrooted"],"fixed-root path choices",path[k,"one fixed root"],
          "elapsed",round(monotonic()-start,1),flush=True)

print("patch total",sum(patch.values()),"path total (one root representative)",
      sum(path.values()),"largest expanded graph explicitly checked",max_order)
print("direct core search totals:",
      sum([2,9,43,238,1449,9613,67120,488169]),"disk cores;",
      sum([32,448,7104,142592,3230464,81766912,2209783808,62714312704]),"markings;",
      sum([1,5,31,190,1216,8246,58578,431043]),"universal proper dynamic witnesses",
      "counted by core")
```
