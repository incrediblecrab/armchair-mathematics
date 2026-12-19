```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from threading import Timer
import networkx as nx
from pysat.solvers import Solver
import time

# Close the gap in the Delta=11 branch: do not assume an 11-vertex
# three-cop residual contains Petersen. Search for induced-minimal cores.
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def paths6(A):
    def go(p, blocked):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield p
            return
        i = p[-1]
        for j in bits(A[i] & ~blocked):
            yield from go(p+(j,), blocked | A[i] | (1 << i))
    for i in range(len(A)):
        yield from go((i,), 1 << i)

def grow(A,s):
    return tuple(a | (((s >> i) & 1) << len(A)) for i,a in enumerate(A)) + (s,)

def one_escapes(A,U):
    cl = [s | (1 << i) for i,s in enumerate(A)]
    T = [U & ~s for s in cl]
    while all(T):
        Q = [sum(1 << r for r in bits(U) if cl[r] & t) for t in T]
        W = T[:]
        for i in range(len(A)):
            for j in bits(cl[i]):
                W[i] &= Q[j]
        if W == T:
            return True
        T = W
    return False

@lru_cache(None)
def rows(B,d):
    k = len(B)
    return tuple(s for s in range(1,1<<k)
                 if s.bit_count() < d and all(B[i].bit_count()<d for i in bits(s))
                 and not next(paths6(grow(grow(B,s),1<<k)),None)
                 and one_escapes(grow(B,s),(1<<k)-1))

def search(B,d,seconds):
    # B=H-N[w]; the d remaining vertices X form N[w]-{w}.
    k = len(B)
    w = k
    X = tuple(range(k+1,k+d+1))
    n = k+d+1
    S = rows(B,d)
    if not S:
        return [],0,True
    top = 1
    F = [[1]]
    def var():
        nonlocal top
        top += 1
        return top
    def add(*ls):
        if 1 in ls:
            return
        F.append([x for x in ls if x != -1])
    def conj(a,b):
        if -1 in (a,b): return -1
        if a == 1: return b
        if b == 1 or a == b: return a
        z = var()
        add(-z,a)
        add(-z,b)
        return z  # positive witnesses only
    E = [[1]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j<k:
            e = 1 if B[i] >> j & 1 else -1
        elif w in (i,j):
            e = 1 if j>w else -1
        else:
            e = var()
        E[i][j] = E[j][i] = e
    for i in range(n):
        unknown = [v for j,v in enumerate(E[i]) if j!=i and v>1]
        slots = d-sum(v==1 for j,v in enumerate(E[i]) if j!=i)
        if slots<0:
            return [],0,True
        for part in combinations(unknown,slots+1):
            add(*(-v for v in part))

    # Order X by their B masks; the first mask can be orbit-minimal in B.
    GB = nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(B)})
    autos = list(nx.isomorphism.GraphMatcher(GB,GB).isomorphisms_iter())
    first = {s for s in S if all(s <= sum(1 << f[i] for i in bits(s)) for f in autos)}
    selectors = []
    for t,x in enumerate(X):
        C = {s:var() for s in S if t or s in first}
        add(*C.values())
        for s,q in C.items():
            for i in range(k):
                add(-q,E[x][i] if s >> i & 1 else -E[x][i])
        if t:
            for a,q in selectors[-1].items():
                for b,p in C.items():
                    if a>b:
                        add(-q,-p)
        selectors.append(C)

    # Deletion/projection necessity in an induced-minimal three-cop core.
    for i in range(n):
        for j in range(n):
            if i!=j:
                add(*(conj(E[i][z],-E[j][z]) for z in range(n) if z not in (i,j)))

    # Exact unrestricted two-cop evasion. T is after the robber moves.
    # I and P factor the universal quantifier over ordered individual cop
    # moves; P implies existence of a safe robber reply. Passes are legal.
    T,P,I = {},{},{}
    for a in range(n):
        for b in range(a,n):
            ts = []
            for r in range(n):
                t = -1 if 1 in (E[a][r],E[b][r]) else var()
                T[a,b,r] = T[b,a,r] = t
                P[a,b,r] = P[b,a,r] = var()
                if t != -1:
                    add(-t,-E[a][r])
                    add(-t,-E[b][r])
                    ts.append(t)
            add(*ts)
    for a in range(n):
        for b in range(n):
            for r in range(n):
                I[a,b,r] = var()
    for a in range(n):
        for b in range(n):
            for r in range(n):
                t = T[a,b,r]
                u = I[a,b,r]
                for j in range(n):
                    if t != -1 and E[a][j]!=-1:
                        add(-t,-E[a][j],I[j,b,r])
                    if E[b][j]!=-1:
                        add(-u,-E[b][j],P[a,j,r])
                if a<=b:
                    add(-P[a,b,r],*(conj(E[r][j],T[a,b,j]) for j in range(n)))

    graphs = []
    cuts = 0
    with Solver(name="cadical195",bootstrap_with=F) as solver:
        # Limited solves keep slow instances from consuming the entire run.
        deadline = time.monotonic()+seconds
        while time.monotonic()<deadline:
            solver.conf_budget(18000)
            sat = solver.solve_limited()
            if sat is None:
                continue
            if not sat:
                return graphs,cuts,True
            model = set(solver.get_model())
            A = tuple(sum(1<<j for j in range(n) if i!=j and E[i][j] in model)
                      for i in range(n))
            bad = list(paths6(A))
            if bad:
                for p in bad:
                    clause = set()
                    for i,j in combinations(range(6),2):
                        v = E[p[i]][p[j]]
                        if abs(v)>1:
                            clause.add(-v if j==i+1 else v)
                    solver.add_clause(list(clause))
                cuts += len(bad)
            else:
                graphs.append(A)
                solver.add_clause([(-E[i][j] if E[i][j] in model else E[i][j])
                                   for i,j in combinations(range(n),2) if E[i][j]>1])
    return graphs,cuts,False

# Degree <=3 at order 11 is impossible by the dominating-biclique/C6
# order bound. At degree >=4, |B|<=6, so two components of order >=4
# cannot fit. Every minimal core not obtained by extending Petersen
# must therefore occur in this census.
N = 11
deadline = time.monotonic()+255
for d in (6,5,4):
    k = N-1-d
    ledger = Counter()
    unresolved = []
    found = []
    for g in nx.graph_atlas_g():
        if len(g)!=k or not nx.is_connected(g):
            continue
        B = tuple(sum(1<<j for j in g[i]) for i in range(k))
        if max(map(int.bit_count,B))>d or next(paths6(B),None) or not one_escapes(B,(1<<k)-1):
            continue
        ledger["B"] += 1
        if time.monotonic()>=deadline:
            unresolved.append(B)
            continue
        ans,cuts,done = search(B,d,min(7,deadline-time.monotonic()))
        ledger["exhausted"] += int(done)
        ledger["P6_cuts"] += cuts
        ledger["models_passing_all_tests"] += len(ans)
        if not done:
            unresolved.append(B)
        for A in ans:
            H = nx.from_dict_of_lists({i:list(bits(s)) for i,s in enumerate(A)})
            if not any(nx.is_isomorphic(H,J) for _,J in found):
                found.append((A,H))
    print("core order,degree,|B|",N,d,k,dict(ledger),"unfinished",unresolved,
          "distinct graphs",[A for A,_ in found],flush=True)
```
