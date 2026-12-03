```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="shore3_"))
src = r'''
from itertools import combinations
from collections import defaultdict, Counter
from pysat.solvers import Solver

def faces(s):
    return tuple(sorted(tuple(sorted(int(c,16) for c in f)) for f in s.split()))

L = faces("019 089 126 167 179 236 345 356 789")
R = faces("01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab")
LM = set(L) - set(faces("089 789"))
RM = set(R) - set(faces("01c 1bc"))
C = range(4)

def incidence(F):
    E = defaultdict(list)
    for f in F:
        for e in combinations(f,2):
            E[e].append(f)
    return dict(E)

def data(F):
    n = 1 + max(map(max,F))
    N = [set() for _ in range(n)]
    I = [[] for _ in range(n)]
    for j,f in enumerate(F):
        for v in f:
            N[v].update(u for u in f if u!=v)
            I[v].append(j)
    return n,N,I

def x(v,c):
    return 4*v+c+1

def short_language(F,M):
    n,N,I = data(F)
    clauses = []
    for v in range(n):
        X = [x(v,c) for c in C]
        clauses.append(X)
        clauses.extend([-a,-b] for a,b in combinations(X,2))
    for f in M:
        clauses.extend([-x(u,c),-x(v,c)] for u,v in combinations(f,2) for c in C)
    for v in range(8,n):
        if not any(F[j] in M for j in I[v]):
            t = min(len(N[v]),3)
            for S in combinations(C,t-1):
                clauses.append([x(u,c) for u in N[v] for c in C if c not in S])
    # Canonical representatives under palette permutations: restricted growth.
    for v in range(8):
        for c in range(1,4):
            clauses.append([-x(v,c)] + [x(u,c-1) for u in range(v)])
    out = {}
    with Solver(name='g4', bootstrap_with=clauses) as s:
        while s.solve():
            m = set(s.get_model())
            a = tuple(next(c for c in C if x(v,c) in m) for v in range(n))
            w = a[:8]
            assert all(len({a[v] for v in f})==3 for f in M)
            assert all(any(F[j] in M for j in I[v]) or
                       len({a[u] for u in N[v]})>=min(3,len(N[v])) for v in range(8,n))
            out[w] = a[8:]
            s.add_clause([-x(v,c) for v,c in enumerate(w)])
    return out

def string(w):
    return ''.join(map(str,w))

def baseline():
    left, right = short_language(L,LM), short_language(R,RM)
    common = sorted(left.keys() & right.keys())
    print("left",len(left),' '.join(map(string,sorted(left))))
    print("right",len(right),"intersection",list(map(string,common)))
    assert len(left)==32 and len(right)==56 and list(map(string,common))==['01201232']
    w = common[0]
    print("compatible off-seam assignments",string(left[w]),string(right[w]))
    assert set(range(8)) <= set().union(*LM)
'''
(work/"shore.py").write_text(src)
exec(src)
baseline()
print("workspace",work)
```
