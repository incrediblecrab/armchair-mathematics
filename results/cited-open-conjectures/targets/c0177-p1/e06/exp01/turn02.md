```python
from itertools import permutations, product, combinations_with_replacement
from collections import Counter, deque
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Three disjoint odd cores. Each column has a single triangle shared by
# all three seeds, one attachment at each of its three distinct ports.
# The three unoriented cyclic orders of the columns specify the host.
def canon(c):
    j = c.index(min(c))
    p = tuple(c[j:] + c[:j])
    return min(p, (p[0],) + p[:0:-1])

def layouts(n):
    a = tuple(range(n))
    cycles = [(0,) + p for p in permutations(range(1,n)) if p[0] < p[-1]]
    seen = set()
    for b,c in combinations_with_replacement(cycles,2):
        if (b,c) in seen:
            continue
        rows = (a,b,c)
        for t,ref in enumerate(rows):
            u,v = [rows[j] for j in range(3) if j != t]
            for s in (-1,1):
                for h in range(n):
                    f = {x:(s*i+h)%n for i,x in enumerate(ref)}
                    q = sorted((canon(tuple(f[x] for x in u)),
                                canon(tuple(f[x] for x in v))))
                    seen.add(tuple(q))
        yield rows

def graph(rows):
    n = len(rows[0]); N = 6*n
    g = [set() for _ in range(N)]
    def edge(i,j):
        assert i != j and j not in g[i]
        g[i].add(j); g[j].add(i)
    for r,row in enumerate(rows):
        for i,j in enumerate(row):
            edge(r*n+j,r*n+row[(i+1)%n])
            edge(r*n+j,3*n+3*j+r)
    for j in range(n):
        for r in range(3):
            edge(3*n+3*j+r,3*n+3*j+(r+1)%3)
    assert all(len(a)==3 for a in g)
    return g

# Exact fast projection onto |D|=1. D must belong to a shared triangle.
# If its column is j, the sole possible core C in each row is at j.
# An unmarked triangle needs C on a port not two steps from a core C;
# its two remaining ports need opposite low colours on their anchors.
def singleton_columns(rows):
    n = len(rows[0]); good = []
    for j in range(n):
        delta = [[(row.index(x)-row.index(j))%n for x in range(n)] for row in rows]
        for phases in product((0,1), repeat=2):
            ph = (0,)+phases
            def ok(x):
                low = [(delta[r][x]%2)^ph[r] for r in range(3)]
                return any(delta[r][x] not in (1,n-1)
                           and low[(r+1)%3] != low[(r+2)%3] for r in range(3))
            if all(ok(x) for x in range(n) if x != j):
                good.append(j); break
    return good

def exact(rows):
    n=len(rows[0]); g=graph(rows); N=len(g)
    seeds=[list(range(r*n,(r+1)*n))+list(range(3*n,N)) for r in range(3)]
    if n==3:
        seeds.extend(list(range(3*n))+list(range(3*n+3*j,3*n+3*j+3))
                     for j in range(n))
    on=lambda i:3*N+i+1
    v=lambda i,c:3*i+c+1
    abc=[[-on(i),v(i,0),v(i,1),v(i,2)] for i in range(N)]
    pairs=[]; dclauses=[]
    for i in range(N):
        ds={i:0}; q=deque([i])
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for w in g[u]:
                if w not in ds: ds[w]=ds[u]+1; q.append(w)
        for j,d in ds.items():
            if j<=i: continue
            pairs.append((i,j,d)); dclauses.append([-i-1,-j-1])
            for c,k in enumerate((1,1,2)):
                if d<=k: abc.append([-v(i,c),-v(j,c)])
    cuts=list(seeds); tries=0
    with Solver(name='g4', bootstrap_with=abc) as A:
        for S in seeds:
            assert not A.solve(assumptions=[on(i) for i in S])
        def witness(D):
            M=set(A.get_model())
            s=''.join('D' if i in D else next('ABC'[c] for c in range(3) if v(i,c) in M)
                      for i in range(N))
            assert all(s[i]!=s[j] or d>dict(A=1,B=1,C=2,D=3)[s[i]] for i,j,d in pairs)
            return s
        good=singleton_columns(rows)
        if good:
            i=3*n+3*good[0]
            assert A.solve(assumptions=[on(j) for j in range(N) if i!=j])
            return 1, len(good), 1, witness({i})
        for k in range(2,N+1):
            bound=CardEnc.atmost(list(range(1,N+1)),k,top_id=N,
                                 encoding=EncType.seqcounter).clauses
            with Solver(name='g4', bootstrap_with=dclauses+bound) as H:
                for S in cuts: H.add_clause([i+1 for i in S])
                while H.solve():
                    D={x-1 for x in H.get_model() if 1<=x<=N}
                    tries+=1
                    if A.solve(assumptions=[on(i) for i in range(N) if i not in D]):
                        assert len(D)==k
                        return k,0,tries,witness(D)
                    S=sorted(x-on(0) for x in A.get_core())
                    assert S and not (set(S)&D)
                    cuts.append(S); H.add_clause([i+1 for i in S])
            with Solver(name='g4', bootstrap_with=dclauses+[[i+1 for i in S] for S in cuts]) as H:
                if not H.solve():
                    assert all(not A.solve(assumptions=[on(i) for i in S]) for S in cuts)
                    print("COUNTEREXAMPLE rows",rows,"edges",[(i,j) for i in range(N) for j in sorted(g[i]) if j>i],
                          "ABC-uncolourable subsets",cuts,flush=True)
                    raise SystemExit
    raise AssertionError

start=monotonic()
for n in (3,5,7):
    hist=Counter(); sg=Counter(); hardest=None; total=0; complete=True
    for rows in layouts(n):
        k,s,t,w=exact(rows)
        hist[k]+=1; sg[s]+=1; total+=t
        if hardest is None or (k,t)>hardest[0]: hardest=((k,t),rows,w)
        if monotonic()-start>270:
            complete=False; break
    print("triple-shared cycles",n,"complete",complete,"layouts",sum(hist.values()),
          "minimum-D",sorted(hist.items()),"feasible singleton columns",sorted(sg.items()),
          "extension tests",total,"hardest",hardest,flush=True)
    if not complete: break
```
