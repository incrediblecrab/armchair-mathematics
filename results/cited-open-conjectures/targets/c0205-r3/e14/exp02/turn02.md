```python
from itertools import combinations
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

# For each best sampled host, test all its spanning subdigraphs, not just
# the one reached by reverse deletion. Allow a (3,3) vertex only if flagged.
records = [
    (((4,32),(19,26),(27,6)), ((3,31),(15,22),(29,8))),
    (((1,22),(19,26),(39,18)), ((1,22),(18,25),(41,20))),
    (((1,29),(4,25),(19,40)), ((4,25),(19,40),(26,5))),
    (((7,28),(19,40),(27,20)), ((7,28),(19,40),(27,20))),
]
V = range(42)
block = [(v-1)%3 if v<21 else (v-21)%3 for v in V]
E = {(x,y) for j in range(21) for d in (0,1,4,14,16)
     for p,l in [((j+d)%21,21+j)] for x,y in [(p,l),(l,p)]}
cuts = [s for i in range(3) for s in combinations(V,i)]

def test(t,u,seconds):
    deadline = monotonic()+seconds
    H = sorted((x,y) for x,y in E
               if not (block[x]==0 and block[y]!=0 and (x,y) not in t)
               and not (block[x]!=1 and block[y]==1 and (x,y) not in u))
    pool = IDPool()
    var = {e:pool.id(('arc',e)) for e in H}
    out = [[y for x,y in H if x==v] for v in V]
    inc = [[x for x,y in H if y==v] for v in V]
    clauses = [[var[e]] for e in set(t)|set(u)]
    flags = []
    high = {}
    for v in V:
        for side,ls in [('o',[var[v,y] for y in out[v]]),
                        ('i',[var[x,v] for x in inc[v]])]:
            # h iff at least four of ls; unconditionally at least three.
            h = high[v,side] = pool.id(('high',v,side))
            for q in combinations(ls,len(ls)-2):
                clauses.append(list(q))
            for q in combinations(ls,len(ls)-3):
                clauses.append([-h,*q])
            for q in combinations(ls,4):
                clauses.append([h,*(-a for a in q)])
        f = pool.id(('defect',v))
        flags.append(f)
        clauses.append([high[v,'o'],high[v,'i'],f])

    # U is the tail shore, A contains U and at most two extra vertices.
    # A selected heavy arc e must have U(source) and not A(target), and
    # every other selected arc must carry U into A. This is equivalent to
    # the sole-crossing partition, with separator A minus U.
    for e in H:
        x,y = e
        if len(out[x])==3 or len(inc[y])==3:
            continue
        U = [pool.id(('U',e,v)) for v in V]
        A = [pool.id(('A',e,v)) for v in V]
        S = [pool.id(('S',e,v)) for v in V if v not in e]
        clauses.extend(CardEnc.atmost(S,2,vpool=pool,encoding=EncType.seqcounter).clauses)
        clauses.append([-var[e],-high[x,'o'],-high[y,'i'],U[x]])
        clauses.append([-A[y]])
        it = iter(S)
        for v in V:
            clauses.append([-U[v],A[v]])
            if v not in e:
                clauses.append([-A[v],U[v],next(it)])
        for a,b in H:
            if (a,b)!=e and a!=y and b!=x:
                clauses.append([-U[a],-var[a,b],A[b]])

    def verify(edges):
        g = [set() for _ in V]
        rev = [set() for _ in V]
        for x,y in edges:
            g[x].add(y)
            rev[y].add(x)
        def reach(adj,root,s):
            R, todo = {root}, [root]
            for a in todo:
                for b in adj[a]-R-s:
                    R.add(b)
                    todo.append(b)
            return R
        bad = set()
        for ss in cuts:
            s = set(ss)
            live = set(V)-s
            root = min(live)
            for adj,back in ((g,False),(rev,True)):
                R = reach(adj,root,s)
                if R!=live:
                    L,W = (live-R,R) if back else (R,live-R)
                    bad.add(tuple(var[a,b] for a,b in H if a in L and b in W))
        if bad:
            return bad,None
        cert = []
        for x,y in sorted(edges):
            g[x].remove(y)
            for ss in combinations(sorted(set(V)-{x,y}),2):
                R = reach(g,x,set(ss))
                if y not in R:
                    W = set(V)-R-set(ss)
                    assert [(a,b) for a,b in edges if a in R and b in W]==[(x,y)]
                    cert.append((x,y,ss,tuple(sorted(R))))
                    break
            else:
                raise AssertionError(('removable',x,y))
            g[x].add(y)
        return None,cert

    lower = 0
    with Cadical195(bootstrap_with=clauses) as solver:
        for limit in (0,1,3,7,11,15,19,23,27):
            gate = pool.id(('limit',limit))
            for c in CardEnc.atmost(flags,limit,vpool=pool,
                                    encoding=EncType.seqcounter).clauses:
                solver.add_clause([-gate,*c])
            while monotonic()<deadline:
                solver.conf_budget(300)
                sat = solver.solve_limited(assumptions=[gate])
                if sat is None:
                    continue
                if not sat:
                    lower = limit+1
                    solver.add_clause([-gate])
                    print('  excluded defect <=',limit,flush=True)
                    break
                m = {a for a in solver.get_model() if a>0}
                edges = {e for e in H if var[e] in m}
                bad,cert = verify(edges)
                if bad:
                    for c in sorted(bad):
                        solver.add_clause(list(c))
                    continue
                d = sum(sum(a==v for a,b in edges)==3 and
                        sum(b==v for a,b in edges)==3 for v in V)
                print('  verified feasible defect',d,'at limit',limit,
                      'arc count',len(edges),flush=True)
                if d==0:
                    print('ZERO edges and (tail,head,S,U) certificate',
                          sorted(edges),cert,flush=True)
                return lower,d
            else:
                return lower,'time limit'
    return lower,'no feasible graph within tested limits'

for overlap,(t,u) in enumerate(records):
    print('overlap',overlap,'exits',t,'entrances',u,flush=True)
    print('proved lower bound, feasible upper bound/status:',
          test(t,u,58),flush=True)
```
