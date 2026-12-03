```python
from collections import Counter, defaultdict
from itertools import combinations
from time import monotonic

def graph(s):
    m = s // 2
    path = {t: tuple((t & ((1 << r)-1)).bit_count() for r in range(s+1))
            for t in range(1 << s)}
    def compatible(a,b):
        x,t,y = a
        X,u,Y = b
        need = max(x+X, y+Y+t.bit_count()+u.bit_count()-s)
        return any(h+k-r >= need for r,(h,k) in enumerate(zip(path[t],path[u])))
    V = [(x,t,y) for x in range(m+1) for y in range(m+1-x)
         for t in path if compatible((x,t,y),(x,t,y))]
    N = [1 << i for i in range(len(V))]
    for i,j in combinations(range(len(V)),2):
        a,b = V[i],V[j]
        if a[0]+a[2] == b[0]+b[2] == m:
            continue
        if compatible(a,b):
            N[i] |= 1 << j
            N[j] |= 1 << i
    groups = defaultdict(list)
    for i,mask in enumerate(N):
        groups[mask].append(i)
    G = list(groups.values())
    A = [sum(1 << j for j,g in enumerate(G) if (N[h[0]] >> g[0]) & 1 and j != i)
         for i,h in enumerate(G)]
    return V,G,A

def indices(bits):
    while bits:
        k = bits & -bits
        yield k.bit_length()-1
        bits ^= k

def explore(s):
    V,G,A = graph(s)
    full = (1 << len(G))-1
    conflict = [full ^ (nb | 1 << i) for i,nb in enumerate(A)]
    todo = full
    components = []
    while todo:
        seen = frontier = todo & -todo
        while frontier:
            reach = 0
            for i in indices(frontier):
                reach |= conflict[i]
            frontier = reach & ~seen
            seen |= frontier
        components.append(seen)
        todo &= ~seen
    print("s",s,"original vertices",len(V),"closed-twin groups",len(G),
          "group sizes",sorted(Counter(map(len,G)).items()),"conflict component sizes",
          sorted(map(int.bit_count,components),reverse=True))
    for component in components:
        if component.bit_count() <= 1:
            continue
        labels = sorted({(x,y) for x,t,y in V})
        units = [tuple(sum((V[k][0],V[k][2]) == lab for k in g) for lab in labels) for g in G]
        hist = set()
        start = monotonic()
        calls = leaves = 0
        def bk(P,X,vec):
            nonlocal calls,leaves
            calls += 1
            if calls % 1024 == 0 and monotonic()-start > 12:
                raise TimeoutError
            if not P:
                if not X:
                    leaves += 1
                    hist.add(vec)
                    if len(hist) >= 100000:
                        raise TimeoutError
                return
            pivot = max(indices(P|X),key=lambda i:(P&A[i]).bit_count())
            for i in indices(P & ~A[pivot]):
                bk(P&A[i],X&A[i],tuple(a+b for a,b in zip(vec,units[i])))
                P ^= 1 << i
                X |= 1 << i
        try:
            bk(component,0,(0,)*len(labels))
            status = "complete"
        except TimeoutError:
            status = "sample only"
        print(status,"component",component.bit_count(),"calls",calls,"maximal cliques",leaves,
              "distinct coefficient vectors",len(hist))

for s in (5,7):
    explore(s)
```
