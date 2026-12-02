```python
from itertools import permutations, product, combinations, combinations_with_replacement
from collections import Counter, defaultdict, deque
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Three core cycles. Every satellite is shared: a column incident to
# three rows is a triangle; a two-row column is a triangle or a diamond.
def canon(c):
    i = c.index(min(c))
    p = tuple(c[i:]+c[:i])
    return min(p, (p[0],)+p[:0:-1])

def layouts(sizes):
    pairs = [(0,1),(0,2),(1,2)]
    rowperms = [f for f in permutations(range(3))
                if all(sizes[i]==sizes[f[i]] for i in range(3))]
    for r in range(1,min(sizes)+1,2):
        pc = [(sizes[i]+sizes[j]-sizes[3-i-j]-r)//2 for i,j in pairs]
        if min(pc)<0 or not sum(pc): continue  # triple-only layouts already tested
        for diamonds in product(*(range(p+1) for p in pc)):
            specs = [((0,1,2),0)]*r
            for ij,p,d in zip(pairs,pc,diamonds):
                specs += [(ij,0)]*(p-d)+[(ij,1)]*d
            groups = defaultdict(list)
            for x,t in enumerate(specs): groups[t].append(x)
            def transform(t,f):
                return (tuple(sorted(f[i] for i in t[0])),t[1])
            desc = sorted(specs)
            if any(sorted(transform(t,f) for t in specs)<desc for f in rowperms):
                continue
            syms = []
            for f in rowperms:
                if sorted(transform(t,f) for t in specs)!=desc: continue
                for targets in product(*(permutations(groups[transform(t,f)]) for t in groups)):
                    perm = [None]*len(specs)
                    for ids,q in zip(groups.values(),targets):
                        for i,j in zip(ids,q): perm[i]=j
                    syms.append((f,perm))
            opts = []
            for i in range(3):
                ids = [x for x,t in enumerate(specs) if i in t[0]]
                opts.append([(ids[0],)+p for p in permutations(ids[1:]) if p[0]<p[-1]])
            seen = set()
            for rows in product(*opts):
                if rows in seen: continue
                for f,perm in syms:
                    image=[None]*3
                    for i,row in enumerate(rows):
                        image[f[i]]=canon(tuple(perm[x] for x in row))
                    seen.add(tuple(image))
                yield specs,rows

def build(specs,rows):
    g=[]; seeds=[set() for _ in rows]; attach={}
    def new(k):
        a=len(g); g.extend(set() for _ in range(k)); return tuple(range(a,a+k))
    def edge(a,b):
        assert a!=b and b not in g[a]
        g[a].add(b); g[b].add(a)
    for i,row in enumerate(rows):
        vs=new(len(row)); seeds[i].update(vs)
        for j,x in enumerate(row):
            attach[i,x]=vs[j]; edge(vs[j],vs[j-1])
    extras=[]
    for x,(rows_here,diamond) in enumerate(specs):
        if diamond:
            a,b,c,d=new(4)
            for u,v in [(a,c),(a,d),(b,c),(b,d),(c,d)]: edge(u,v)
            for i,u in zip(rows_here,(a,b)):
                edge(attach[i,x],u); seeds[i].update((u,c,d))
        else:
            tri=new(3)
            for j,u in enumerate(tri): edge(u,tri[j-1])
            for i,u in zip(rows_here,tri):
                edge(attach[i,x],u); seeds[i].update(tri)
            if len(rows_here)==3 and all(len(rows[i])==3 for i in rows_here):
                extras.append(set(tri)|{attach[i,y] for i in rows_here for y in rows[i]})
    assert max(map(len,g))==3
    return g,seeds+extras

def test(g,seeds):
    n=len(g); on=lambda i:3*n+i+1
    v=lambda i,c:3*i+c+1
    abc=[[-on(i),v(i,0),v(i,1),v(i,2)] for i in range(n)]
    near=[]; bans=[]
    for i in range(n):
        ds={i:0}; q=deque([i])
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for w in g[u]:
                if w not in ds: ds[w]=ds[u]+1; q.append(w)
        for j,d in ds.items():
            if j<=i: continue
            near.append((i,j,d)); bans.append([-i-1,-j-1])
            for c,lim in enumerate((1,1,2)):
                if d<=lim: abc.append([-v(i,c),-v(j,c)])
    cuts=[tuple(sorted(S)) for S in seeds]
    tries=0
    with Solver(name='g4',bootstrap_with=abc) as A:
        assert all(not A.solve(assumptions=[on(i) for i in S]) for S in cuts)
        for k in range(1,n+1):
            bound=CardEnc.atmost(list(range(1,n+1)),k,top_id=n,
                                 encoding=EncType.seqcounter).clauses
            with Solver(name='g4',bootstrap_with=bans+bound) as H:
                for S in cuts: H.add_clause([i+1 for i in S])
                while H.solve():
                    D={i-1 for i in H.get_model() if 1<=i<=n}
                    tries+=1
                    if A.solve(assumptions=[on(i) for i in range(n) if i not in D]):
                        assert len(D)==k
                        m=set(A.get_model())
                        colors=[3 if i in D else next(c for c in range(3) if v(i,c) in m)
                                for i in range(n)]
                        assert all(colors[i]!=colors[j] or d>(1,1,2,3)[colors[i]]
                                   for i,j,d in near)
                        return k,tries,''.join('ABCD'[c] for c in colors)
                    S=tuple(sorted(x-on(0) for x in A.get_core()))
                    assert S and D.isdisjoint(S)
                    cuts.append(S); H.add_clause([i+1 for i in S])
            with Solver(name='g4',bootstrap_with=bans+[[i+1 for i in S] for S in cuts]) as H:
                if not H.solve():
                    assert all(not A.solve(assumptions=[on(i) for i in S]) for S in cuts)
                    print("COUNTEREXAMPLE edges",[(i,j) for i in range(n) for j in sorted(g[i]) if j>i],
                          "ABC-uncolourable sets",cuts,flush=True)
                    raise SystemExit
    raise AssertionError

start=monotonic()
for sizes in [(3,3,3),(3,3,5),(3,5,5),(5,5,5),(3,5,7),(3,7,7),(5,5,7)]:
    hist=Counter(); bytype=defaultdict(Counter); hardest=None; total=0; complete=True
    for specs,rows in layouts(sizes):
        g,seeds=build(specs,rows)
        k,t,w=test(g,seeds)
        h=(sum(len(s)==3 for s,d in specs),sum(d for s,d in specs))
        bytype[h][k]+=1; hist[k]+=1; total+=t
        if hardest is None or (k,t)>hardest[0]: hardest=((k,t),specs,rows,w)
        if monotonic()-start>265: complete=False; break
    print("sizes",sizes,"complete",complete,"minimum-D",sorted(hist.items()),
          "extension tests",total,"hardest",hardest,flush=True)
    if sizes==(5,5,5):
        print("555 by (triple columns, diamonds)",
              [(h,sorted(c.items())) for h,c in sorted(bytype.items())],flush=True)
    if not complete: break
```
