```python
from itertools import product, combinations
from collections import Counter
from pysat.solvers import Solver

# Cell types 0,1 use diagonals AC,BD; type 2 has one central vertex.
# A,B,C,D = top left, top right, bottom right, bottom left.
def repeated(g):
    adj = [set() for _ in range(46)]
    V = set(range(28))
    X = lambda x,y: 4*x+y
    F = {}
    incident = {v:set() for v in range(46)}
    for x,y in product(range(6), range(3)):
        a,b,c,d = X(x,y),X(x+1,y),X(x+1,y+1),X(x,y+1)
        z = 28+3*x+y
        fs = ([(a,b,c),(a,c,d)], [(a,b,d),(b,c,d)],
              [(a,b,z),(b,c,z),(c,d,z),(d,a,z)])[g[y]]
        for k,f in enumerate(fs):
            F[x,y,k] = f
            V.update(f)
            for u,v in combinations(f,2):
                adj[u].add(v); adj[v].add(u)
            for v in f:
                incident[v].add((y,k))
    path = [[X(x,y) for x in range(0,7,2)] for y in (0,3)]
    retained = set(sum(path,[]))
    S = Solver(name='g4')
    var = lambda v,i: 1+4*v+i
    for v in sorted(V|{46,47}):
        p = [var(v,i) for i in range(4)]
        S.add_clause(p)
        for u,w in combinations(p,2): S.add_clause([-u,-w])
    def diff(u,v,guard=()):
        for i in range(4):
            S.add_clause([*guard,-var(u,i),-var(v,i)])
    for apex,P in zip((46,47),path):
        for v in P: diff(v,apex)
        for u,v in zip(P,P[1:]): diff(u,v)
    S.add_clause([var(46,3)])  # global color symmetry only
    strong = 193
    keys = sorted(set((y,k) for x,y,k in F))
    mark = {key:194+j for j,key in enumerate(keys)}
    for (x,y,k),f in F.items():
        for u,v in combinations(f,2):
            diff(u,v,[-mark[y,k]])
            diff(u,v,[-strong])
    for v in sorted(V-retained):
        n = adj[v]
        for absent in combinations(range(4),5-min(3,len(n))):
            see = [var(w,i) for w in n for i in absent]
            S.add_clause([-strong,*see])
            S.add_clause([*(mark[key] for key in incident[v]),*see])

    # Independently expand the two fans, their tips and all selected grid tips.
    def check(masks):
        pos = set(S.get_model())
        col = {v:next(i for i in range(4) if var(v,i) in pos)
               for v in V|{46,47}}
        N = {v:set(adj[v]) if v in V else set() for v in col}
        def edge(u,v):
            N[u].add(v); N[v].add(u)
        def tip(f):
            v = max(col)+1
            rest = set(range(4))-{col[u] for u in f}
            assert len(rest)==1
            col[v]=rest.pop(); N[v]=set()
            for u in f: edge(v,u)
        for (x,y,k),f in F.items():
            if masks[y]>>k & 1: tip(f)
        for apex,P in zip((46,47),path):
            for u in P: edge(apex,u)
            for u,v in zip(P,P[1:]):
                edge(u,v); tip((u,v,apex))
        assert all(len({col[w] for w in n})>=min(3,len(n)) for n in N.values())
        return tuple(col[v] for v in (46,47))
    nm = [4 if h<2 else 16 for h in g]
    if S.solve(assumptions=[strong,*(-a for a in mark.values())]):
        check((0,0,0))
        check(tuple(t-1 for t in nm))
        S.delete()
        return True,nm[0]*nm[1]*nm[2],0,None
    good=bad=0; hit=None
    for masks in product(*(range(t) for t in nm)):
        asm=[-strong]+[a if masks[y]>>k&1 else -a for (y,k),a in mark.items()]
        if S.solve(assumptions=asm):
            check(masks); good+=1
        else:
            bad+=1
            if hit is None: hit=masks
    S.delete()
    return False,good,bad,hit

cnt=Counter(); failures=[]; hits=[]
for g in product(range(3),repeat=3):
    strong,good,bad,hit=repeated(g)
    cnt['geometries']+=1; cnt['mark_arrays_pass']+=good
    cnt['strong_geometries']+=strong; cnt['strong_mark_arrays']+=strong*good
    cnt['mark_arrays_fail']+=bad
    if not strong: failures.append(g)
    if bad: hits.append((g,hit,bad))
print(dict(cnt))
print("No marking-independent proper-core witness:",failures)
print("Two-sided rejections:",hits)
```
