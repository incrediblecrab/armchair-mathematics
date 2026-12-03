```python
from collections import Counter
from itertools import permutations, product
from math import perm
import networkx as nx

codes = [
    (6,4,30955), (7,5,478442), (8,6,4576588), (8,6,17159500),
    (8,6,21353804), (8,6,23450956), (8,6,64067144), (8,6,64067148),
    (9,6,554030412), (9,6,8062604872), (9,6,8066799176),
    (9,7,5153920112), (9,8,9540257200), (9,8,35172554352),
    (9,8,35176892064)
]

def sphere_faces(N):
    n = len(N)
    m2 = sum(map(len,N))
    goal = 2 - n + m2//2
    darts = {(a,b): i for i,(a,b) in enumerate(
        (a,b) for a,p in enumerate(N) for b in p)}
    choices = []
    for x,p in enumerate(N):
        opts = []
        for tail in permutations(p[1:]):
            r = (p[0],) + tail
            if x == 0 and r[1] > r[-1]:
                continue
            opts.append(tuple((darts[a,x],darts[x,r[(i+1)%len(r)]])
                              for i,a in enumerate(r)))
        choices.append(opts)
    src = [a for a,b in darts]
    # Incrementally joining directed successor chains cannot undo a closed
    # facial walk. Each as-yet-unassigned successor can close at most one.
    nxt = [-1]*m2
    def rec(t,closed,missing):
        if closed > goal or closed + missing < goal:
            return
        if t == n:
            if closed == goal:
                seen = set()
                F = []
                for i in range(m2):
                    if i in seen:
                        continue
                    f = []
                    while i not in seen:
                        seen.add(i)
                        f.append(src[i])
                        i = nxt[i]
                    F.append(tuple(f))
                assert len(F) == goal
                yield F
            return
        x = order[t]
        for opt in choices[x]:
            inc = 0
            for i,j in opt:
                nxt[i] = j
                while j != i and nxt[j] != -1:
                    j = nxt[j]
                inc += j == i
            yield from rec(t+1,closed+inc,missing-len(opt))
            for i,j in opt:
                nxt[i] = -1
    order = sorted(range(n),key=lambda x:len(choices[x]))
    yield from rec(0,0,m2)

def edge(a,b):
    return tuple(sorted((a,b)))

def ear_requirements(face,k,E):
    f = list(face)
    add = set()
    while len(f)>3:
        i = next((i for i,x in enumerate(f) if x<=k),None)
        if i is None:
            break
        a,b = f[i-1],f[(i+1)%len(f)]
        e = edge(a,b)
        if a==b or min(a,b)<=k or e in E or e in add:
            return None
        add.add(e)
        f.pop(i)
    return add

def words(n,q):
    def rec(w,used):
        if len(w)==n:
            yield w,perm(q,used)
        else:
            for c in range(min(q,used+1)):
                yield from rec(w+(c,),max(used,c+1))
    return rec((),0)

total = Counter()
for n,k,z in codes:
    E = {(j,i) for i in range(n) for j in range(i)
         if (z >> (i*(i-1)//2+j)) & 1}
    N = [tuple(y for y in range(n) if edge(x,y) in E) for x in range(n)]
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(E)
    assert nx.is_connected(G) and len(N[0]) in (4,5)
    assert all(len(p) in (2,3) for p in N[1:k+1])
    H = nx.Graph()
    H.add_nodes_from(range(n))
    for p in N[1:k+1]:
        H.add_edges_from((a,b) for a in p for b in p if a<b)
    Q = list(H.edges())
    by_seen = Counter()
    for w,mult in words(n,4):
        if all(w[a]!=w[b] for a,b in Q):
            by_seen[len({w[i] for i in N[0]})] += mult
    assert not any(t>=3 for t in by_seen)
    if not by_seen:
        K = max(nx.find_cliques(H),key=len)
        count5 = sum(mult for w,mult in words(n,5)
                     if all(w[a]!=w[b] for a,b in Q))
        print("guards alone UNSAT:",z,"original edges",sorted(E),
              "inequalities",sorted(edge(a,b) for a,b in Q),
              "largest inequality clique",sorted(K),"5-color H maps",count5)
    hist = Counter()
    min_direct = n+1
    for F in sphere_faces(N):
        # Cheap topological obstruction: a nontriangle with a locked-locked
        # edge cannot be made triangular on that side while fixing both stars.
        direct = sum(len(f)>3 and any(max(x,f[i-1])<=k for i,x in enumerate(f))
                     for f in F)
        min_direct = min(min_direct,direct)
        forced = [ear_requirements(f,k,E) for f in F]
        bad = sum(a is None for a in forced)
        hist[bad] += 1
        total["sphere rotations"] += 1
        total["outer trials"] += len(F)
        for outer in range(len(F)):
            req = [a for i,a in enumerate(forced) if i!=outer]
            if any(a is None for a in req):
                continue
            if sum(map(len,req)) != len(set().union(*req)):
                continue
            print("SURVIVOR",n,k,z,"outer",outer,"faces",F,"forced",req,flush=True)
            total["survivors"] += 1
    assert hist
    print((n,k,z),"degree",len(N[0]),"H maps by target palette size",
          sorted(by_seen.items()),"rotations by #unfillable faces",sorted(hist.items()),
          "minimum #faces with a locked-locked obstruction",min_direct,flush=True)
print("totals over distinct incidence-reduced order-9-search certificates",dict(total))
```
