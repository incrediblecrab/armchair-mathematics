```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def path(A, k):
    full = (1 << len(A)) - 1
    def dfs(v, allowed, P):
        if len(P) == k:
            return P
        if allowed.bit_count() < k-len(P):
            return None
        rest = allowed & ~A[v]
        for u in bits(allowed & A[v]):
            ans = dfs(u, rest, P+(u,))
            if ans is not None:
                return ans
    for v in range(len(A)):
        ans = dfs(v, full ^ (1 << v), (v,))
        if ans is not None:
            return ans

def make(k, S, edges, m=1):
    A = [0]*(k+m*len(S))
    def add(u,v):
        A[u] |= 1 << v
        A[v] |= 1 << u
    for v in range(k):
        add(v,(v+1)%k)
    for i,s in enumerate(S):
        for v in bits(s):
            for a in range(m):
                add(v,k+i*m+a)
    for i,j in edges:
        for a in range(m):
            for b in range(m):
                add(k+i*m+a,k+j*m+b)
    return A

def domination(A, limit):
    B = [a | 1 << i for i,a in enumerate(A)]
    F = (1 << len(A))-1
    def dfs(rem, left):
        if not rem:
            return ()
        if not left:
            return None
        u = min(bits(rem), key=lambda v:B[v].bit_count())
        for v in sorted(bits(B[u]), key=lambda v:-(rem & B[v]).bit_count()):
            tail = dfs(rem & ~B[v], left-1)
            if tail is not None:
                return (v,)+tail
    for d in range(1,limit+1):
        D = dfs(F,d)
        if D is not None:
            return D

def run(k, max_seconds):
    start = monotonic()
    C = make(k,[],[])
    # A cycle-only (k-3)-set can be missed only by traces in its
    # three-vertex complement. Delete larger traces; use one common index.
    S = [s for s in range(1<<k) if 2 <= s.bit_count() <= 3 and
         not any(s == (1<<v | 1<<((v+1)%k)) for v in range(k))]
    sel = list(range(1,len(S)+1))
    top = len(S)
    clauses = []
    for T in combinations(range(k),3):
        omit = sum(1<<v for v in T)
        if any(not (a & ~omit) for v,a in enumerate(C) if v in T):
            continue
        clauses.append([sel[i] for i,s in enumerate(S) if not (s & ~omit)])
    cover_count = len(clauses)
    ed = {}
    counts = Counter()
    for i,j in combinations(range(len(S)),2):
        top += 1
        ed[i,j] = top
        ok = []
        for b in (0,1):
            if path(make(k,[S[i],S[j]],[(0,1)] if b else []),k) is None:
                ok.append(b)
        counts[tuple(ok)] += 1
        if len(ok) < 2:
            clause = [-sel[i],-sel[j]]
            if ok:
                clause += [top if ok[0] else -top]
            clauses.append(clause)
    print("k",k,"eligible traces",len(S),"cycle cover constraints",cover_count,
          "pair allowed bits",dict(counts),flush=True)

    def decode(model):
        positive = {x for x in model if x>0}
        I = [i for i in range(len(S)) if sel[i] in positive]
        E = [(a,b) for a,b in combinations(range(len(I)),2)
             if ed[I[a],I[b]] in positive]
        return I,E

    def refine(solver, cap=15000):
        for step in range(cap):
            if monotonic()-start > max_seconds:
                return "budget",step,None
            if not solver.solve():
                return "UNSAT",step,None
            I,E = decode(solver.get_model())
            P = path(make(k,[S[i] for i in I],E),k)
            if P is None:
                return "SAT",step,(I,E)
            J = sorted(v-k for v in P if v>=k)
            Eset = set(E)
            nogood = [-sel[I[a]] for a in J]
            for a,b in combinations(J,2):
                z = ed[I[a],I[b]]
                nogood.append(-z if (a,b) in Eset else z)
            clauses.append(nogood)
            solver.add_clause(nogood)
        return "budget",cap,None

    with Solver(name='g4',bootstrap_with=clauses) as so:
        status,steps,witness = refine(so)
    print("unbounded trace count:",status,"lazy path clauses",steps,flush=True)
    if status != "SAT":
        return
    I,E = witness
    # Descend until UNSAT to certify minimal trace count for this filter.
    while len(I)>1 and monotonic()-start < max_seconds:
        bnd = len(I)-1
        cnf = CardEnc.atmost(sel,bnd,top_id=top,encoding=EncType.seqcounter)
        with Solver(name='g4',bootstrap_with=clauses+cnf.clauses) as so:
            status,steps,witness = refine(so)
        print("at most",bnd,":",status,"new path clauses",steps,flush=True)
        if status != "SAT":
            break
        I,E = witness
    masks = [S[i] for i in I]
    print("representative: masks",masks,"type edges",E,flush=True)
    # Independent twins per trace: the unequal-index and equal-index
    # between-type bits coincide. Test genuine domination, not just cycle cops.
    for m in (1,2,k):
        A = make(k,masks,E,m)
        D = domination(A,k-3)
        print("  m,n",m,len(A),"dominating <=k-3 (None means none):",D,
              flush=True)

for k,secs in [(6,55),(7,65),(8,75),(9,60)]:
    run(k,secs)
```
