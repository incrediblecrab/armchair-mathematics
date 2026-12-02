```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Census at order 17. Distinguish an induced stub with <=1 induced root
# edge: unlike just an induced stub, this can join ANY induced-stub side.
def canon(A):
    def rec(P):
        while True:
            masks = [sum(1 << u for u in C) for C in P]
            Q = []
            for C in P:
                if len(C) == 1:
                    Q.append(C)
                else:
                    g = {}
                    for u in C:
                        sig = tuple((A[u] & m).bit_count() for m in masks)
                        g.setdefault(sig, []).append(u)
                    Q.extend(g[s] for s in sorted(g))
            if len(Q) == len(P):
                break
            P = Q
        opt = [(len(C),i) for i,C in enumerate(P) if len(C)>1]
        if not opt:
            V = [C[0] for C in P]
            return tuple(sum(1<<j for j,u in enumerate(V[:i]) if A[v]>>u & 1)
                         for i,v in enumerate(V))
        _,i = min(opt)
        C = P[i]
        vals, tried = [], []
        for v in C:
            if any(not ((A[v]^A[u]) & ~((1<<v)|(1<<u))) for u in tried):
                continue
            tried.append(v)
            vals.append(rec(P[:i]+[[v],[u for u in C if u!=v]]+P[i+1:]))
        return min(vals)
    return rec([[0]]+([list(range(1,len(A)))] if len(A)>1 else []))

def generate(n, deadline):
    seen = set()
    def visit(A):
        if monotonic()>deadline:
            raise TimeoutError
        free = [3-(i==0)-a.bit_count() for i,a in enumerate(A)]
        if len(A)==n and sum(free)%2:
            return
        key = canon(A)
        if key in seen:
            return
        seen.add(key)
        if not any(free):
            if len(A)==n:
                yield A
            return
        v = next(i for i,f in enumerate(free) if f)
        d = free[v]
        avail = [i for i,f in enumerate(free) if f and i!=v and not (A[v]>>i&1)]
        for k in range(max(0,len(A)+d-n),min(d,len(avail))+1):
            for old in combinations(avail,k):
                B = list(A)+[0]*(d-k)
                for u in (*old,*range(len(A),len(B))):
                    B[u] |= 1<<v
                    B[v] |= 1<<u
                yield from visit(tuple(B))
    yield from visit((0,))

def profile(A):
    E = [(u,v) for u in range(len(A)) for v in range(u+1,len(A)) if A[u]>>v&1]
    ends = [(1<<u)|(1<<v) for u,v in E]
    B = [i for i,y in enumerate(ends) if y&A[0]]
    r,s = [i for i,(u,v) in enumerate(E) if u==0]
    T = [tuple(range(6*i+1,6*i+7)) for i in range(len(E))]
    F = []
    for i,(u,v) in enumerate(E):
        F.append(T[i])
        F.extend((-a,-b) for a,b in combinations(T[i],2))
        for j in range(i):
            if ends[j]&ends[i]:
                colors = range(6)
            elif ends[j]&(A[u]|A[v]):
                colors = range(2,6)
            else:
                continue
            F.extend((-T[i][c],-T[j][c]) for c in colors)

    def verify(w):
        for c in range(6):
            es = [e for i,e in enumerate(E) if w[i]==c]
            U = {v for e in es for v in e}
            assert len(U)==2*len(es)
            if c>=2:
                assert sum(u in U and v in U for u,v in E)==len(es)

    with Solver(name='g4', bootstrap_with=F) as S:
        def witness(extra):
            if not S.solve(assumptions=extra):
                return None
            model = set(S.get_model())
            w = tuple(next(c for c,t in enumerate(row) if t in model) for row in T)
            verify(w)
            return w

        for b in range(1,5):
            restrict = [-T[i][c] for i in B for c in range(2+b,6)]
            w = witness(restrict)
            if w is not None:
                assert len({w[i] for i in B if w[i]>=2})==b
                break
        else:
            raise AssertionError(("unrestricted UNSAT",E))
        if b==4:
            print("FORCED ORDINARY: root 0, edges, colors",E,w,flush=True)
            raise SystemExit
        # Ordinary stub named 0: neither edge at the root may use 0.
        ordinary = 0 not in (w[r],w[s]) or 1 not in (w[r],w[s])
        if not ordinary:
            ordinary = witness([-T[r][0],-T[s][0]]) is not None
        # Induced stub named 5: color 5 absent on B. Ordinary-color
        # symmetry lets us name a root ordinary edge 0 in the extra tests.
        flexible = min(w[r],w[s])<2
        if not flexible:
            res = [-T[i][5] for i in B]
            flexible = any(witness(res+[T[i][0]]) is not None for i in (r,s))
        return (b,ordinary,flexible), (E,''.join(map(str,w)))

t0 = monotonic()
hist, examples = Counter(), {}
try:
    for A in generate(17,t0+272):
        key,ex = profile(A)
        hist[key] += 1
        if key not in examples:
            examples[key] = ex
            print("first",key,"root 0, lex edges, colors",ex,flush=True)
except TimeoutError:
    complete = False
else:
    complete = True
print("p=17 complete?",complete,"tested",sum(hist.values()),
      "(b, ordinary stub, induced stub with <=1 induced root edge):",
      sorted(hist.items()),"seconds",round(monotonic()-t0,1))
```
