```python
from itertools import combinations, permutations
from pysat.solvers import Minisat22

# Upper-triangular adjacency lists, in vertex order.
bases = {
    "B": [(1,2,3),(2,4),(5,),(6,7),(6,7),(8,9),(8,),(9,),(9,),()],
    "H": [(1,4,5),(6,7),(4,6,8),(5,7,8),(9,),(10,),(11,),(12,),(13,),
          (10,13),(11,),(12,),(13,),()],
    "A": [(1,2,3),(2,3),(4,),(5,),(6,7),(6,8),(9,),(8,9),(9,),()],
    "C": [(1,2,3),(2,4),(5,),(6,7),(6,8),(7,8),(9,),(9,),(9,),()]
}
lines = [(1,4,5),(1,6,7),(2,4,6),(2,5,7),(3,4,7),(3,5,6)]

def base_adj(rows):
    a = [[] for _ in rows]
    for v,row in enumerate(rows):
        for u in row:
            a[v].append(u)
            a[u].append(v)
    return [sorted(nb) for nb in a]

def expanded(a, sites):
    offsets, g = [], []
    def join(u,v):
        g[u].append(v)
        g[v].append(u)
    for v in range(len(a)):
        t = len(g)
        offsets.append(t)
        if v not in sites:
            g.append([])
        else:
            g.extend([] for _ in range(13))
            for j,line in enumerate(lines):
                for p in line:
                    join(t+p-1,t+7+j)
    for v,nb in enumerate(a):
        for i,u in enumerate(nb):
            if v < u:
                join(offsets[v]+(i if v in sites else 0),
                     offsets[u]+(a[u].index(v) if u in sites else 0))
    return offsets, g

def check(g,c):
    assert len(g) == len(c)
    for v,nb in enumerate(g):
        assert len(nb) == len(set(nb)) == 3 and v not in nb
        colours = {c[u] for u in nb}
        assert c[v] not in colours and len(colours) == 2

def singleton_witness(g):
    F = []
    def x(v,k): return 4*v+k+1
    for v,nb in enumerate(g):
        row = [x(v,k) for k in range(4)]
        F.append(row)
        F.extend([-p,-q] for p,q in combinations(row,2))
        for u in nb:
            if u < v:
                F.extend([-x(v,k),-x(u,k)] for k in range(4))
        a,b,c = nb
        F.extend([-x(a,k),-x(b,k),-x(c,k)] for k in range(4))
        F.extend([-x(a,i),-x(b,j),-x(c,k)] for i,j,k in permutations(range(4),3))
    with Minisat22(bootstrap_with=F) as s:
        assert s.solve()
        model = set(s.get_model())
    c = [next(k for k in range(4) if x(v,k) in model) for v in range(len(g))]
    check(g,c)
    return c

def unrestricted_prefix_counts(g,order):
    # Restricted-growth strings enumerate every colour partition exactly once.
    rank = {v:i for i,v in enumerate(order)}
    earlier = [[u for u in g[v] if rank[u]<rank[v]] for v in range(len(g))]
    closing = [[] for _ in g]
    for nb in g:
        closing[max(nb,key=rank.__getitem__)].append(nb)
    counts, c = [0]*(len(g)+1), [-1]*len(g)
    def visit(i,used):
        counts[i] += 1
        if i == len(g):
            return
        v = order[i]
        for k in range(used+1):
            if any(c[u]==k for u in earlier[v]):
                continue
            c[v] = k
            if all(len({c[u] for u in nb})==2 for nb in closing[v]):
                visit(i+1,max(used,k+1))
        c[v] = -1
    visit(0,0)
    return counts

for name,rows in bases.items():
    a = base_adj(rows)
    n = len(a)
    order = [0,1,4,5,2,6,7,3,8,9,10,11,12,13] if name=="H" else list(range(n))
    counts = unrestricted_prefix_counts(a,order)
    assert counts[-1] == 0
    print(name,"unrestricted empty-mask prefix counts",counts,flush=True)

    # For each possible first substitution, store its checked witness and
    # an explicit extension block for each remaining site.
    templates = []
    for r in range(n):
        off,g = expanded(a,{r})
        col = singleton_witness(g)
        original = [col[t:t+(13 if v==r else 1)] for v,t in enumerate(off)]
        repair = []
        for v,nb in enumerate(a):
            if v==r:
                repair.append(original[r])
                continue
            p = original[v][0]
            E = [original[u][a[u].index(v) if u==r else 0] for u in nb]
            repeated = next(k for k in E if E.count(k)==2)
            single = next(k for k in E if k!=repeated)
            spare, = set(range(4))-{p,repeated,single}
            linecols = [k for e in E for k in [single if e==repeated else spare]*2]
            repair.append([p]*3+[repeated]*4+linecols)
        templates.append((original,repair))

    verified = 0
    for size in range(1,n+1):
        for S in combinations(range(n),size):
            sites = set(S)
            original,repair = templates[S[0]]
            col = [k for v in range(n) for k in (repair[v] if v in sites else original[v])]
            _,g = expanded(a,sites)
            check(g,col)
            verified += 1
    assert verified == (1<<n)-1
    print(name,"nonempty masks with explicitly expanded and checked four-colouring",
          verified,"maximum order",13*n,flush=True)
```
