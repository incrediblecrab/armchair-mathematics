```python
from collections import deque
from itertools import combinations
from multiprocessing import get_context
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

N = 42
V = range(N)
pairs = list(combinations(V, 2))
def span(a, b):
    return min(b-a, N-b+a)
rim = [e for e in pairs if span(*e) == 1]
masks = []
for t in combinations(range(N-20+1), 20):
    s = tuple(x+i for i, x in enumerate(t))
    if not (s[0] == 0 and s[-1] == N-1):
        masks.append(frozenset(s))
assert len(set(masks)) == len(masks) == 441

def distances(edges):
    adj = [[] for _ in range(2*N)]
    for a,b in edges:
        for p in (0,1):
            u,v = 2*a+p,2*b+1-p
            adj[u].append(v)
            adj[v].append(u)
    out = []
    for a in V:
        d = [1000]*(2*N)
        d[2*a] = 0
        q = deque([2*a])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == 1000:
                    d[v] = d[u]+1
                    q.append(v)
        out.append(d)
    return out

def case(L, solver_name):
    start = monotonic()
    # The all-even rim mask minus any one vertex must be blocked,
    # so a same-parity chord exists. Rotate a shortest one to (0,L).
    base = rim + [(0,L)]
    D = distances(base)
    C = [e for e in pairs if span(*e)>1 and
         (span(*e)%2 or span(*e)>=L) and D[e[0]][2*e[1]]>=12]
    assert (0,L) in C
    x = {e:i+2 for i,e in enumerate(C)}
    top = 1+len(C)
    T = 1                         # variable 1 is fixed true
    F = -1
    cnf = [[T], [x[0,L]]]
    def fresh():
        nonlocal top
        top += 1
        return top
    def add(*lits):
        if T not in lits:
            cnf.append([l for l in lits if l != F])

    for s in masks:
        cnf.append([x[a,b] for a,b in C if a in s and b in s])
    ct = CardEnc.atleast(list(x.values()), bound=10, top_id=top,
                         encoding=EncType.seqcounter)
    cnf.extend(ct.clauses)
    top = ct.nv

    inside = {e:fresh() for e in C}
    outside = {e:fresh() for e in C}
    cnf.append([inside[0,L]])      # exchange the pages if needed
    for e in C:
        i,o,h = inside[e],outside[e],x[e]
        cnf.extend(([-i,-o],[-i,h],[-o,h],[-h,i,o]))
    for j,e in enumerate(C):
        a,b = e
        for f in C[j+1:]:
            c,d = f
            if a<c<b<d or c<a<d<b:
                cnf.extend(([-inside[e],-inside[f]],[-outside[e],-outside[f]]))
            # Two chords and two base walks forming a short odd closed walk.
            if any(D[a][2*u+p]+D[b][2*v+1-p]<=9
                   for u,v in ((c,d),(d,c)) for p in (0,1)):
                cnf.append([-x[e],-x[f]])

    # Eager, exact odd-girth encoding: R[t][a][b] means that a walk
    # of length t must be allowed. Actual walks force these flags true.
    # An odd closed walk of length <=11 can be padded to length 11,
    # and then split as two length-5 walks from a root plus one edge.
    edges = [(a,b,T) for a,b in rim] + [(a,b,x[a,b]) for a,b in C]
    R = [None, [[F]*N for _ in V]]
    for a,b,h in edges:
        R[1][a][b] = R[1][b][a] = T if (a,b)==(0,L) else h
    for t in range(2,6):
        rt = [[F]*N for _ in V]
        for a in V:
            for b in range(a,N):
                if D[a][2*b+t%2]<=t:
                    val = T
                elif D[a][2*b+1-t%2]<=11-t:
                    val = F
                else:
                    val = fresh()
                rt[a][b] = rt[b][a] = val
                if t>=3:
                    add(-R[t-2][a][b],val)
        prev = R[-1]
        for a,b,h in edges:
            for u in V:
                add(-h,-prev[u][a],rt[u][b])
                add(-h,-prev[u][b],rt[u][a])
        R.append(rt)
    for a,b,h in edges:
        for u in V:
            add(-h,-R[5][u][a],-R[5][u][b])

    print("case",L,"chords",len(C),"vars",top,"clauses",len(cnf),flush=True)
    with Solver(name=solver_name,bootstrap_with=cnf) as sol:
        del cnf
        ok = sol.solve()
        if not ok:
            print("EXACT UNSAT, shortest same-parity span",L,
                  "seconds",round(monotonic()-start,2),flush=True)
            return
        positive = set(v for v in sol.get_model() if v>0)
    pages = [[e for e in C if page[e] in positive] for page in (inside,outside)]
    chosen = pages[0]+pages[1]
    E = rim+chosen
    assert len(set(E)) == len(E)
    for page in pages:
        assert not any(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(page,2))
    ds = distances(E)
    og = min(ds[v][2*v+1] for v in V)
    assert og>=13 and all(any(a in s and b in s for a,b in chosen) for s in masks)
    for k in range(19,0,-1):
        with Solver(name=solver_name) as sol:
            for a,b in E:
                sol.add_clause([-1-a,-1-b])
            sol.append_formula(CardEnc.atleast(list(range(1,N+1)),k,top_id=N,
                                               encoding=EncType.seqcounter))
            if sol.solve():
                I = [v for v in V if v+1 in set(sol.get_model())]
                assert len(I)==k and all(a not in I or b not in I for a,b in E)
                print("COUNTEREXAMPLE pages",pages,"odd girth",og,
                      "alpha",k,"maximum set",I,"5W-11A",5*N-11*k,flush=True)
                return

if __name__ == "__main__":
    for name in ("cadical195","cadical153","glucose4"):
        try:
            with Solver(name=name):
                break
        except Exception as exc:
            print("solver unavailable",name,type(exc).__name__,flush=True)
    print("rim masks",len(masks),"solver",name,flush=True)
    ctx = get_context("fork")
    deadline = monotonic()+280
    for ix,L in enumerate((20,18,16,14,12)):
        p = ctx.Process(target=case,args=(L,name))
        p.start()
        p.join(max(1,(deadline-monotonic())/(5-ix)))
        if p.is_alive():
            p.terminate()
            p.join()
            print("UNRESOLVED within slice, span",L,flush=True)
        elif p.exitcode:
            print("FAILED span",L,"exit",p.exitcode,flush=True)
```
