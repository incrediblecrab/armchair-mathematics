```python
from functools import lru_cache
from collections import Counter, deque
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

# Batch colored profiles as well as uncolored ones. Different W values at
# one colored position are PARALLEL types, never consecutive occurrences.
# A certificate for a batch specializes to each skeleton in that batch.
# Failure on a batch is not evidence against any one skeleton: bisect it.
start = monotonic()

def key(xs):
    return tuple(sorted(set(xs)))

@lru_cache(None)
def bits(x):
    z = []
    while x:
        b = x & -x
        z.append(b.bit_length()-1)
        x -= b
    return tuple(z)

D = [sum(1 << h for h in range(16) if not h & ~p) for p in range(16)]
has = [sum(1 << h for h in range(16) if h & p == p) for p in range(16)]

@lru_cache(None)
def pull(a,c):
    return sum(1 << h for h in range(16) if a >> (h|c) & 1)

@lru_cache(None)
def push(a,c):
    return sum(1 << j for j in {h|c for h in bits(a)})

@lru_cache(None)
def maximal(a):
    return tuple(h for h in bits(a)
                 if not any(j != h and h & j == h for j in bits(a)))

@lru_cache(None)
def lattice(X):
    J = set()
    for x in X:
        J |= {x} | {x|y for y in J}
    A = set()
    for x in sorted(J):
        A |= {x} | {x&y for y in A}
    return tuple(sorted(A))

def words(w=(), cnt=()):
    if len(w) == 8:
        yield (0,)+w+(0,)
        return
    for j in range(min(4,len(cnt)+1)):
        if j == len(cnt):
            yield from words(w+(1<<j,),cnt+(1,))
        elif cnt[j] == 1:
            yield from words(w+(1<<j,),cnt[:j]+(2,)+cnt[j+1:])

def skeletons(c):
    P = [0]
    for b in c[1:]:
        P.append(P[-1]|b)
    def visit(v,X,tail):
        G = lattice(X)
        if not v:
            yield ((1,),G)+tail
            return
        d = D[P[v-1]]
        for a in key(x & has[c[v]] for x in G):
            Y = key([x & d for x in X]+[pull(a,c[v]) & d])
            yield from visit(v-1,Y,((a,),G)+tail)
    yield from visit(8,(32767,),((32767,),))

def test(c, rows, lo, hi):
    gaps = [set() for _ in range(19)]
    for row in rows[lo:hi]:
        for g, vals in zip(gaps,row):
            g.update(vals)
    cs = [c[i//2] if i%2 == 0 else 0 for i in range(19)]
    n = sum(map(len,gaps))
    if n > 135 and hi-lo > 1:
        return "split",n,0
    A, C, L, K, live = [], [], [], [], []
    F = [0]*19
    for i in reversed(range(18)):
        F[i] = F[i+1]|cs[i+1]
    reachable = 1
    for i,vals in enumerate(gaps):
        d = has[15 ^ F[i]]
        new = 0
        for a in sorted(vals):
            h = push(reachable,cs[i]) & a
            A.append(a); C.append(cs[i]); L.append(i); live.append(d)
            K.append(h & d)
            new |= h
        reachable |= new
    # K bounds live histories passing only through hypothetical winning
    # masks. Same-gap steps add no colors and cannot enlarge this bound.
    if all(len(maximal(k)) <= 2 for k in K):
        return "width",n,0

    T = [pull(a,b) for a,b in zip(A,C)]
    cnf = []
    N = 0
    def var():
        nonlocal N
        N += 1
        return N
    R = [[[var() if k >> h & 1 else 0 for h in range(16)]
          for q in range(2)] for k in K]
    assert R[0][0][0]
    cnf.append([R[0][0][0]])
    dispatch = {}
    later = [tuple(w for w in range(n) if L[w] > L[v] or
                   (L[v]%2 and L[w] == L[v])) for v in range(n)]
    for v in range(n-1):
        if not K[v]:
            continue
        dest = [w for w in later[v] if w != v and push(K[v],C[w]) & live[w]]
        pairs = sorted((sum(1<<w for w in dest if T[w] >> h & 1),h)
                       for h in maximal(A[v]))
        M = []
        for s,h in sorted(pairs,key=lambda p:(p[0].bit_count(),p)):
            if not any(t & s == t for t,_ in M):
                M.append((s,h))
        U = sorted({w for s,_ in M for w in bits(s)})
        H = bits(K[v])
        for q in range(2):
            guards = {}
            for w in U:
                gs = (var(),var())
                for h in H:
                    j = h|C[w]
                    if live[w] >> j & 1:
                        for b,g in enumerate(gs):
                            z = R[w][b][j]
                            cl = [-g,-R[v][q][h]]
                            cnf.append(cl+[z] if z else cl)
                guards[w] = gs
            selectors = []
            for s,_ in M:
                z = var()
                selectors.append(z)
                for w in bits(s):
                    cnf.append([-z,*guards[w]])
            cnf.append(selectors)
            dispatch[v,q] = (M,selectors,guards)
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        solver.conf_budget(1800 if hi-lo > 1 else 80000)
        ans = solver.solve_limited()
        if ans is not True:
            return ("unsat" if ans is False else "unknown"),n,len(cnf)
        yes = {x for x in solver.get_model() if x > 0}

    # Independent replay on ordinary masks. At a type/bit choose a winning
    # witness x. EVERY original Eve edge is available from x; at an original
    # Adam vertex at least one legal edge is available from x. Replay all
    # edges available from x, including same-type and automatically dead ones.
    todo = deque([(0,0,0)])
    seen = set(todo)
    while todo:
        v,q,h = todo.popleft()
        assert h != 15 and A[v] >> h & 1
        if not live[v] >> h & 1:
            continue
        M,sel,guards = dispatch[v,q]
        _,x = next(p for p,z in zip(M,sel) if z in yes)
        for w in later[v]:
            if not T[w] >> x & 1:
                continue
            j = h|C[w]
            assert j != 15 and A[w] >> j & 1
            if not live[w] >> j & 1:
                continue
            b = q if v == w else next(b for b,g in enumerate(guards[w]) if g in yes)
            u = (w,b,j)
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return "sat",n,len(cnf)

stats = Counter()
covered = Counter()
wordstats = []
unknown = []
digest = sha256()
peak = (0,)
last = -1
for i,c in enumerate(words()):
    rows = list(skeletons(c))
    stack = [(0,len(rows))]
    local = Counter()
    while stack and monotonic()-start < 241:
        lo,hi = stack.pop()
        ans,n,size = test(c,rows,lo,hi)
        stats[ans] += 1
        if ans in ("width","sat"):
            covered[ans] += hi-lo
            local[ans] += hi-lo
            digest.update(f"{i}/{lo}/{hi}/{ans}\n".encode())
            if size > peak[0]:
                peak = (size,n,i,lo,hi)
        elif hi-lo > 1:
            mid = (lo+hi)//2
            stack.extend([(mid,hi),(lo,mid)])
        else:
            local[ans] += 1
            unknown.append((i,lo,ans,c,tuple(v[0] for v in rows[lo][::2])))
    wordstats.append((i,len(rows),dict(local)))
    if stack:
        print("first unfinished word and remaining rank intervals:",i,stack)
        break
    last = i
print("complete word indices 0 through",last,"of 0..104; rows by method:",dict(covered))
print("template calls including nonterminal splits:",dict(stats))
print("singleton template failures (not acyclic counterexamples):",len(unknown),unknown[:5])
print("per-word (word index, skeleton count, certified or unresolved counts):",wordstats)
print("largest successful CNF (clauses, types, word, rank_lo, rank_hi):",peak)
print("successful batch ledger SHA256:",digest.hexdigest(),"seconds:",round(monotonic()-start,2))
```
