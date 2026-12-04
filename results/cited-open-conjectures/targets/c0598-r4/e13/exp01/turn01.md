```python
from itertools import combinations, combinations_with_replacement, product
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def paths(A, length):
    def extend(path, available):
        if len(path) == length:
            if path[0] < path[-1]:
                yield tuple(path)
            return
        u = path[-1]
        for v in bits(A[u] & available):
            yield from extend(path + [v], available & ~A[u] & ~(1 << v))
    for u in range(len(A)):
        yield from extend([u], ((1 << len(A)) - 1) ^ (1 << u))

def build(masks, extra_edges=()):
    A = [(1 << ((i-1)%6)) | (1 << ((i+1)%6)) for i in range(6)]
    for m in masks:
        u = len(A)
        A.append(m)
        for v in bits(m):
            A[v] |= 1 << u
    for u,v in extra_edges:
        A[u] |= 1 << v
        A[v] |= 1 << u
    return A

def cop_game(A, k):
    n = len(A)
    N = [a | (1 << i) for i,a in enumerate(A)]
    rows = list(combinations_with_replacement(range(n), k))
    index = {C:i for i,C in enumerate(rows)}
    W, moves = [], []
    for C in rows:
        forbidden = 0
        for c in C:
            forbidden |= N[c]
        W.append(((1<<n)-1) & ~forbidden)
        moves.append({index[tuple(sorted(D))] for D in product(*(bits(N[c]) for c in C))})
    hist = []
    root = index.get((1,2,3))
    while True:
        hist.append((sum(bool(w) for w in W), sum(w.bit_count() for w in W),
                     None if root is None else bool(W[root] & 32)))
        reach = []
        for w in W:
            m = 0
            for r in bits(w):
                m |= N[r]
            reach.append(m)
        new = W.copy()
        for i,ds in enumerate(moves):
            for d in ds:
                new[i] &= reach[d]
                if not new[i]:
                    break
        if new == W:
            return hist
        W = new

# Reuse the old q for the rotation relay. The same six oriented roots
# then recur forever. At each root also require its other relay and pincer.
allowed = [m for m in range(64) if next(paths(build([m]),6),None) is None]
slots = []
for j in range(6):
    p,x,v,y,q,r = [(a-j)%6 for a in range(6)]
    for cops in [(y,x,p),(p,v,q)]:
        slots.append([m for m in allowed if m & (1<<r) and
                      all(not m & (1<<c) for c in cops)])
print("root cycle masks: rotation, other relay, pincer:",
      [m for m in allowed if m & 32 and not m & 7], slots[0], slots[1])
types = sorted(set().union(*map(set,slots)))
# Within this closed-rotation test, multiple vertices of one mask cover
# identical obligations; keeping one preserves P6-freeness.
sel = {m:i+1 for i,m in enumerate(types)}
edges = list(combinations(types,2))
edge = {ab:len(types)+i+1 for i,ab in enumerate(edges)}
top = len(types)+len(edges)
base = [[sel[m] for m in slot] for slot in slots]
for a,b in edges:
    for present in (False,True):
        A = build([a,b],[(6,7)] if present else [])
        if next(paths(A,6),None) is not None:
            base.append([-sel[a],-sel[b],-edge[a,b] if present else edge[a,b]])
print("distinct useful masks",types,"initial clauses",len(base))
cuts = set()
for bound in range(1,len(types)+1):
    card = CardEnc.atmost(list(sel.values()),bound,top_id=top,encoding=EncType.seqcounter)
    with Solver(name="g4",bootstrap_with=base+list(cuts)+card.clauses) as S:
        while S.solve():
            pos = {z for z in S.get_model() if z>0}
            chosen = [m for m in types if sel[m] in pos]
            A = build(chosen,[(i+6,j+6) for i,j in combinations(range(len(chosen)),2)
                              if edge[chosen[i],chosen[j]] in pos])
            bad = list(paths(A,6))
            if not bad:
                break
            for P in bad:
                extra = [v for v in P if v>=6]
                clause = [-sel[chosen[v-6]] for v in extra]
                for i,j in combinations(sorted(extra),2):
                    e = edge[chosen[i-6],chosen[j-6]]
                    clause.append(-e if e in pos else e)
                c = tuple(sorted(clause))
                if c not in cuts:
                    cuts.add(c)
                    S.add_clause(c)
        else:
            print("extra vertices <=",bound,"UNSAT; cumulative path cuts",len(cuts))
            continue
        print("minimum extra vertices",bound,"masks",chosen,"earlier-neighbor masks",
              [A[i] & ((1<<i)-1) for i in range(6,len(A))])
        print("induced P5, P6 counts",*[sum(1 for _ in paths(A,h)) for h in (5,6)])
        for k in (1,2,3):
            print("cops",k,"(nonempty rows, surviving states, original root survives)",cop_game(A,k))
        break
else:
    print("No fixed-cycle realization; fresh rotation replies must be explored.")
```
