```python
from itertools import combinations, combinations_with_replacement, permutations, product, islice
from collections import defaultdict, Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool

rim = range(6)
rpairs = list(combinations(rim, 2))
def re(a, b):
    return (a-b) % 6 in (1, 5)

# Tabulate the six-set obstructions once, classified by the number d of
# exterior vertices and the induced graphs on the two sides of the cut.
def templates(d):
    m = 6-d
    ep = list(combinations(range(m,6),2))
    rp = list(combinations(range(m),2))
    bad = defaultdict(set)
    for p in permutations(rim):
        if p[0] > p[-1]:
            continue
        def e(a,b):
            return abs(p[a]-p[b]) == 1
        em = sum(int(e(a,b))<<i for i,(a,b) in enumerate(ep))
        rm = sum(int(e(a,b))<<i for i,(a,b) in enumerate(rp))
        cross = sum(int(e(i,m+j))<<(m*j+i) for j in range(d) for i in range(m))
        bad[em,rm].add(cross)
    return bad, rp
templates_by_d = {d:templates(d) for d in (1,2,3)}

def exact_d(d, T):
    m = 6-d
    k = d*(d-1)//2
    bad, rp = templates_by_d[d]
    good = np.ones((1<<k,) + (len(T),)*d, dtype=bool)
    for rr in combinations(rim,m):
        rm = sum(int(re(rr[a],rr[b]))<<i for i,(a,b) in enumerate(rp))
        proj = np.array([sum(((t>>v)&1)<<i for i,v in enumerate(rr))
                         for t in T], dtype=int)
        cross = 0
        for j in range(d):
            shape = [1]*d
            shape[j] = len(T)
            cross = cross | (proj.reshape(shape) << (j*m))
        for em in range(1<<k):
            if bad[em,rm]:
                lut = np.ones(1<<(m*d), dtype=bool)
                lut[list(bad[em,rm])] = False
                good[em] &= lut[cross]
    return good

Tfull = [i+1 for i,g in enumerate(exact_d(1,list(range(1,64)))[0]) if g]
P = exact_d(2,Tfull)
Q = exact_d(3,Tfull)
ix = {t:i for i,t in enumerate(Tfull)}
print("distinct-type pairs globally incompatible even if nonadjacent:",
      sum(not P[:,a,b].any() for a,b in combinations(range(len(Tfull)),2)))
C = list(combinations_with_replacement(rim,3))
ci = {c:i for i,c in enumerate(C)}
M = [sorted({ci[tuple(sorted(d))] for d in product(*[
    [(v-1)%6,v,(v+1)%6] for v in c])}) for c in C]

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def p6_sets(A, active):
    def ext(p, avail):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield tuple(sorted(p))
            return
        v = p[-1]
        for w in bits(A[v] & avail):
            yield from ext(p+(w,), avail & ~A[v])
    for v in bits(active):
        yield from ext((v,), active ^ (1<<v))

def search(T, seconds):
    # One optional vertex per specified mask. W(C,r) certifies indefinite
    # evasion on this one graph, not in the union of possible transition sets.
    n = 6+len(T)
    V = range(n)
    out = range(6,n)
    ti = {v:ix[T[v-6]] for v in out}
    ids = IDPool()
    prs = {v:ids.id(('present',v)) for v in out}
    E = {(a,b):ids.id(('edge',a,b)) for a,b in combinations(out,2)}
    def fixed(a,b):
        if a==b: return True
        if a>b: a,b = b,a
        return re(a,b) if b<6 else bool(T[b-6] & (1<<a))
    clauses = []
    for (a,b),e in E.items():
        clauses += [[-e,prs[a]],[-e,prs[b]]]
        for k in (0,1):
            if not P[k,ti[a],ti[b]]:
                clauses.append([-prs[a],-prs[b], -e if k else e])
    for xyz in combinations(out,3):
        ii = tuple(ti[v] for v in xyz)
        es = [E[p] for p in combinations(xyz,2)]
        for k in range(8):
            if not Q[(k,)+ii]:
                clauses.append([-prs[v] for v in xyz]+[
                    -e if (k>>i)&1 else e for i,e in enumerate(es)])
    W = [{r:ids.id(('win',i,r)) for r in V if not any(fixed(c,r) for c in cop)}
         for i,cop in enumerate(C)]
    for i, win in enumerate(W):
        clauses.append(list(win.values()))
        clauses.extend([[-w,prs[r]] for r,w in win.items() if r>=6])
    reply = {}
    for j,win in enumerate(W):
        for r in V:
            options = []
            for s,w in win.items():
                if r==s or min(r,s)<6:
                    if fixed(r,s):
                        options.append(w)
                elif P[1,ti[r],ti[s]]:
                    e = E[tuple(sorted((r,s)))]
                    y = ids.id(('reply',j,r,s))
                    clauses.extend([[-y,w],[-y,e]])
                    options.append(y)
            reply[j,r] = options
    for i,win in enumerate(W):
        for r,w in win.items():
            for j in M[i]:
                clauses.append([-w]+reply[j,r])
    print("instance",len(T),"optional vertices,",ids.top,"variables,",len(clauses),
          "initial clauses",flush=True)
    t0 = monotonic()
    cuts = rounds = 0
    with Solver(name='g4', bootstrap_with=clauses) as sol:
        while monotonic()-t0 < seconds:
            sol.conf_budget(3000)
            sat = sol.solve_limited()
            if sat is None:
                continue
            if not sat:
                print("UNSAT for this palette with one vertex per type;",
                      rounds,"models,",cuts,"additional path clauses",flush=True)
                return
            model = set(sol.get_model())
            selected = [v for v in out if prs[v] in model]
            active = 63 | sum(1<<v for v in selected)
            A = [0]*n
            for a,b in combinations(bits(active),2):
                if (E[a,b] in model if a>=6 else fixed(a,b)):
                    A[a] |= 1<<b
                    A[b] |= 1<<a
            obstructions = list(islice(p6_sets(A,active),3000))
            if not obstructions:
                safe = [sum(1<<r for r in win if active & (1<<r)) for win in W]
                layers = []
                while True:
                    layers.append(sum(x.bit_count() for x in safe))
                    reply_mask = [sum(1<<r for r in bits(active) if (A[r]|(1<<r)) & x)
                                  for x in safe]
                    ns = safe[:]
                    for i,moves in enumerate(M):
                        for j in moves:
                            ns[i] &= reply_mask[j]
                    if ns==safe: break
                    safe = ns
                assert all(safe)
                print("FOUND rim-restricted evasion, exhaustive induced P6 count 0")
                print("exterior labels (rim masks hex):",[hex(T[v-6]) for v in selected])
                print("exterior edges by mask:",[(hex(T[a-6]),hex(T[b-6]))
                      for a,b in combinations(selected,2) if A[a] & (1<<b)])
                print("restricted safe-state layers:",layers,
                      "fixed-point multiplicities:",sorted(Counter(x.bit_count() for x in safe).items()))
                return
            for ob in obstructions:
                ext = [v for v in ob if v>=6]
                assert len(ext)>=4
                sol.add_clause([-prs[v] for v in ext]+[
                    -E[a,b] if A[a] & (1<<b) else E[a,b] for a,b in combinations(ext,2)])
            cuts += len(obstructions)
            rounds += 1
        print("budget reached, not an exclusion;",rounds,"models,",cuts,"cuts",flush=True)

search([t for t in Tfull if t.bit_count()==2 or t in (0x15,0x2a)],45)
search([t for t in Tfull if t.bit_count()<=3],100)
```
