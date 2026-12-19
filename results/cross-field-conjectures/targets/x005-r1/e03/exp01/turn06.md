```python
from functools import lru_cache
from collections import Counter, deque
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

# Finish the unbounded-gap test. Repeat all of word 91 so that the
# stopping point within that word is immaterial. Replay width certificates
# as actual controllers too, using the same independent checker as for SAT.
start = monotonic()

def key(xs):
    return tuple(sorted(set(xs)))

@lru_cache(None)
def bits(a):
    out = []
    while a:
        b = a & -a
        out.append(b.bit_length()-1)
        a -= b
    return tuple(out)

D = [sum(1 << h for h in range(16) if h & p == h) for p in range(16)]
has = [sum(1 << h for h in range(16) if h & p == p) for p in range(16)]

@lru_cache(None)
def pull(a,c):
    return sum(1 << h for h in range(16) if a >> (h|c) & 1)

@lru_cache(None)
def push(a,c):
    return sum(1 << j for j in {h|c for h in bits(a)})

@lru_cache(None)
def maxima(a):
    return tuple(h for h in bits(a) if not any(j != h and j & h == h for j in bits(a)))

@lru_cache(None)
def lattice(X):
    J = set()
    for x in X:
        J |= {x} | {x|y for y in J}
    A = set()
    for x in sorted(J):
        A |= {x} | {x&y for y in A}
    return tuple(sorted(A))

def words(w=(),cnt=()):
    if len(w)==8:
        yield (0,)+w+(0,)
        return
    for j in range(min(4,len(cnt)+1)):
        if j==len(cnt):
            yield from words(w+(1<<j,),cnt+(1,))
        elif cnt[j]==1:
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

def check_skeleton(c,row):
    W = tuple(z[0] for z in row[::2])
    P = 0
    for g in range(9):
        P |= c[g]
        generators = key(pull(W[j],c[j]) & D[P] for j in range(g+1,10))
        assert row[2*g+1] == lattice(generators)
        assert any(z & has[c[g]] == W[g] for z in row[2*g+1])
    assert W[0] == 1 and W[-1] == 32767

def replay(c,types,policy):
    # Only the certificate (witness, edge-to-output-bit map) is used here.
    # No CNF variables, support reductions, or K bounds enter this checker.
    # A missing expired color is irrevocable, so that play can be retired.
    seen = {(0,0,0)}
    todo = deque(seen)
    while todo:
        v,q,h = todo.popleft()
        t,a = types[v]
        assert a >> h & 1 and h != 15
        future = 0
        for j in range(t//2+1,9):
            future |= c[j]
        if h|future != 15:
            continue
        assert t != 18
        x,edges = policy[v,q]
        assert a >> x & 1
        for w,(u,b) in enumerate(types):
            if not (u > t or (u == t and u%2)):
                continue
            col = c[u//2] if u%2 == 0 else 0
            if not b >> (x|col) & 1:
                continue
            j = h|col
            assert j != 15 and b >> j & 1
            q1 = edges.get(w,q)
            state = (w,q1,j)
            if state not in seen:
                seen.add(state)
                todo.append(state)
    return len(seen)

def test(c,rows,lo,hi):
    stages = [set() for _ in range(19)]
    for row in rows[lo:hi]:
        for pool,vals in zip(stages,row):
            pool.update(vals)
    types = [(t,a) for t,z in enumerate(stages) for a in sorted(z)]
    n = len(types)
    if n > 135 and hi-lo > 1:
        return "split",0
    cs = [c[i//2] if i%2 == 0 else 0 for i in range(19)]
    future = [0]*19
    for i in reversed(range(18)):
        future[i] = future[i+1]|cs[i+1]
    A = [a for t,a in types]
    C = [cs[t] for t,a in types]
    live = [has[15 ^ future[t]] for t,a in types]
    K = []
    reached = 1
    for t,pool in enumerate(stages):
        m = push(reached,cs[t])
        add = 0
        for a in sorted(pool):
            add |= m & a
            K.append(m & a & has[15 ^ future[t]])
        reached |= add
    T = [pull(a,b) for a,b in zip(A,C)]
    later = [tuple(w for w,(u,_) in enumerate(types) if u>t or (u==t and t%2))
             for t,_ in types]
    policy = {}
    if all(len(maxima(k))<=2 for k in K):
        for v in range(n):
            for q,x in enumerate(maxima(K[v])):
                edges = {}
                for w in later[v]:
                    j = x|C[w]
                    if T[w]>>x&1 and live[w]>>j&1:
                        edges[w] = next(b for b,y in enumerate(maxima(K[w])) if j&y==j)
                policy[v,q] = (x,edges)
        return "width",replay(c,types,policy)

    N = 0
    cnf = []
    def new():
        nonlocal N
        N += 1
        return N
    R = [[[new() if k>>h&1 else 0 for h in range(16)] for q in range(2)] for k in K]
    cnf.append([R[0][0][0]])
    dispatch = {}
    for v in range(n-1):
        if not K[v]:
            continue
        dest = [w for w in later[v] if w!=v and push(K[v],C[w]) & live[w]]
        pairs = [(sum(1<<w for w in dest if T[w]>>x&1),x) for x in maxima(A[v])]
        M = []
        for s,x in sorted(pairs,key=lambda p:(p[0].bit_count(),p)):
            if not any(t&s==t for t,_ in M):
                M.append((s,x))
        U = sorted({w for s,_ in M for w in bits(s)})
        for q in range(2):
            guards = {}
            for w in U:
                gs = (new(),new())
                for h in bits(K[v]):
                    j = h|C[w]
                    if live[w]>>j&1:
                        for b,g in enumerate(gs):
                            r = R[w][b][j]
                            cl = [-g,-R[v][q][h]]
                            cnf.append(cl+[r] if r else cl)
                guards[w] = gs
            selectors = []
            for s,_ in M:
                z = new()
                selectors.append(z)
                for w in bits(s):
                    cnf.append([-z,*guards[w]])
            cnf.append(selectors)
            dispatch[v,q] = (M,selectors,guards)
    with Solver(name='g4',bootstrap_with=cnf) as solver:
        solver.conf_budget(1800 if hi-lo>1 else 80000)
        ans = solver.solve_limited()
        if ans is not True:
            return ("unsat" if ans is False else "unknown"),0
        yes = {z for z in solver.get_model() if z>0}
    for vq,(M,sel,guards) in dispatch.items():
        s,x = next(p for p,z in zip(M,sel) if z in yes)
        edges = {w:next(b for b,g in enumerate(guards[w]) if g in yes) for w in bits(s)}
        policy[vq] = (x,edges)
    return "sat",replay(c,types,policy)

allwords = list(words())
assert len(set(allwords))==105
counts = Counter()
calls = Counter()
fail = []
ledger = sha256()
wordstats = []
maxreplay = (0,)
for i in range(91,105):
    c = allwords[i]
    rows = list(skeletons(c))
    for row in rows:
        check_skeleton(c,row)
    stack = [(0,len(rows))]
    local = Counter()
    while stack and monotonic()-start<246:
        lo,hi = stack.pop()
        ans,sz = test(c,rows,lo,hi)
        calls[ans] += 1
        if ans in ("sat","width"):
            counts[ans] += hi-lo
            local[ans] += hi-lo
            ledger.update(f"{i}/{lo}/{hi}/{ans}\n".encode())
            if sz>maxreplay[0]:
                maxreplay = (sz,i,lo,hi)
        elif hi-lo>1:
            mid=(lo+hi)//2
            stack.extend([(mid,hi),(lo,mid)])
        else:
            fail.append((i,lo,ans,c,tuple(x[0] for x in rows[lo][::2])))
    wordstats.append((i,len(rows),dict(local)))
    if stack:
        print("unfinished word and remaining intervals:",i,stack)
        break
print("word results:",wordstats)
print("rows by certificate:",dict(counts),"calls:",dict(calls))
print("unresolved singleton templates:",len(fail),fail[:4])
print("largest replay (reachable triples, word, rank_lo, rank_hi):",maxreplay)
print("ledger SHA256:",ledger.hexdigest(),"seconds:",round(monotonic()-start,2))
```
