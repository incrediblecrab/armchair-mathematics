```python
from itertools import product, combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

# Try to certify arbitrary circumferences by concatenating open strips.
# Both ends have the SAME radial line (0,1) or (0,1,2), innermost first.
# At a join, right and left strips supply complementary neighborhood colors.
def strip(d, n, budget):
    tic = monotonic()
    W = n+1
    H = W*(d+1)
    m = n*d
    def V(r,i): return r*W+i
    def T(t,k): return 1+7*t+k
    def X(v,c): return 1+7*m+4*v+c
    def one(S,lits):
        S.add_clause(lits)
        for a,b in combinations(lits,2): S.add_clause([-a,-b])
    def ok(k,cs):
        if k>=4: return True
        a,b,c,e=cs
        p,q,s,t=(a,c,b,e) if k<2 else (b,e,a,c)
        return s not in (p,q) and t not in (p,q) and (
            p==q or (s!=t)==bool(k%2))
    fixed=[set() for _ in range(H+1)]
    inc=[[] for _ in range(H+1)]
    cells=[]
    def edge(a,b):
        fixed[a].add(b); fixed[b].add(a)
    for r in range(d+1):
        for i in range(W):
            v=V(r,i)
            edge(v,H if r==0 else V(r-1,i))
            if i<n: edge(v,v+1)
    for r in range(d):
        for i in range(n):
            q=(V(r,i),V(r,i+1),V(r+1,i+1),V(r+1,i))
            for h,v in enumerate(q): inc[v].append((len(cells),4+h%2,q[(h+2)%4]))
            cells.append(q)
    colors=set(range(4))
    # Each test (v,U) requires an incident lock or a neighbor colored in U.
    tests=[]
    for r in range(d+1):
        for i in range(1,n):
            for P in combinations(range(4),2):
                tests.append((V(r,i),colors-set(P)))
    tests.append((V(0,0),{0,2}))  # fixed neighbors have colors 1 and 3
    if d==2: tests.append((V(1,0),{1,3}))  # radial neighbors are 0 and 2
    vertical=d-1
    endcolor=2 if d==1 else 0
    tests.append((V(d,n),{endcolor}))
    tests.append((V(d,0),colors-{endcolor,vertical}))

    with Solver(name='g4') as F, Solver(name='g4') as A:
        for t in range(m):
            for S in (F,A):
                one(S,[T(t,k) for k in range(6)])
                S.add_clause([-T(t,6),T(t,4),T(t,5)])
                for k in (4,5): S.add_clause([-T(t,k),T(t,6)])
        for v in range(H+1): one(F,[X(v,c) for c in range(4)])
        F.add_clause([X(H,3)])
        for r in range(d+1):
            for i in (0,n): F.add_clause([X(V(r,i),r)])
        for i in range(W):
            F.add_clause([-X(i,3)])
            if i<n:
                for c in range(3): F.add_clause([-X(i,c),-X(i+1,c)])
        for c in (1,2): F.add_clause([X(i,c) for i in range(W)])
        for t,q in enumerate(cells):
            for cs in product(range(4),repeat=4):
                bad=[-X(v,c) for v,c in zip(q,cs)]
                for k in range(4):
                    if not ok(k,cs): F.add_clause([-T(t,k)]+bad)
        fresh=X(H,3)
        for v,U in tests:
            cl=[X(u,c) for u in fixed[v] for c in U]
            for t,k,u in inc[v]:
                cl.append(-T(t,6))
                fresh+=1
                F.add_clause([-fresh,T(t,k)])
                F.add_clause([-fresh]+[X(u,c) for c in U])
                cl.append(fresh)
            F.add_clause(cl)

        fa=7*m
        @lru_cache(None)
        def term(xs):
            nonlocal fa
            if len(xs)==1: return xs[0]
            fa+=1
            for x in xs: A.add_clause([-fa,x])
            return fa
        def block(c):
            bad=set()
            for t,q in enumerate(cells):
                cs=tuple(c[v] for v in q)
                for k in range(4):
                    if not ok(k,cs): bad.add(T(t,k))
            for v,U in tests:
                if all(c[u] not in U for u in fixed[v]):
                    bad.add(term(tuple(T(t,6 if c[u] not in U else 9-k)
                                       for t,k,u in inc[v])))
            A.add_clause(sorted(bad))
        it=0
        while monotonic()-tic < budget:
            if not A.solve():
                print("UNIVERSAL STRIP",d,n,"words",6**m,"witnesses",it,
                      "seconds",round(monotonic()-tic,2),flush=True)
                return True
            model=set(A.get_model())
            word=[next(k for k in range(6) if T(t,k) in model) for t in range(m)]
            if not F.solve(assumptions=[T(t,k) for t,k in enumerate(word)]):
                print("fixed seam fails (NOT graph unsat)",d,n,
                      '/'.join(''.join(map(str,word[r*n:(r+1)*n])) for r in range(d)),
                      "after",it,flush=True)
                return False
            model=set(F.get_model())
            c=[next(k for k in range(4) if X(v,k) in model) for v in range(H+1)]
            for v,U in tests:
                assert (any(word[t]<4 for t,k,u in inc[v])
                        or any(c[u] in U for u in fixed[v])
                        or any(word[t]==k and c[u] in U for t,k,u in inc[v]))
            assert all(ok(k,tuple(c[v] for v in q)) for k,q in zip(word,cells))
            block(c)
            block([c[V(r,n-i)] for r in range(d+1) for i in range(W)]+[3])
            it+=1
        print("budget, incomplete",d,n,"witnesses",it,flush=True)
        return None

for d, lengths, budget in [(1,range(3,10),3),(2,range(3,10),29)]:
    good=[n for n in lengths if strip(d,n,budget)]
    print("concatenable certified lengths",d,good,flush=True)
```
