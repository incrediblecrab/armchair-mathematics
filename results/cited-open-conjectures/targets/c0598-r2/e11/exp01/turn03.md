```python
from collections import Counter, deque
from itertools import combinations, combinations_with_replacement
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

reps = [853036, 853037, 1051774, 1180788, 1180922, 1573950]

def residual(m):
    H = [set() for _ in range(15)]
    for u,v in combinations(range(15), 2):
        i,x = divmod(u,5)
        j,y = divmod(v,5)
        d = (y-x) % 5
        b = (15+2*i+min(d,5-d)-1 if i == j
             else {(0,1):0,(0,2):5,(1,2):10}[i,j]+d)
        if m & (1 << b):
            H[u].add(v)
            H[v].add(u)
    return H

def path_ends(A, S):
    S = set(S)
    ns = {u: S & A[u] for u in S}
    ends = [u for u in S if len(ns[u]) == 1]
    if len(ends) != 2 or any(len(ns[u]) != 2 for u in S-set(ends)):
        return ()
    seen = {ends[0]}
    fringe = seen.copy()
    while fringe:
        fringe = set.union(*(ns[u] for u in fringe))-seen
        seen |= fringe
    return tuple(ends) if seen == S else ()

def footprints(H):
    clauses = []
    for S in combinations(range(15),4):
        for u in path_ends(H,S):
            clauses.append((u,set(S)-{u}))
    avail = [u for u in range(15) if len(H[u]) < 7]
    return [t for k in range(1,7) for xs in combinations(avail,k)
            if all(u not in (t := frozenset(xs)) or not t.isdisjoint(rest)
                   for u,rest in clauses)] if clauses else [
                       frozenset(xs) for k in range(1,7) for xs in combinations(avail,k)]

def with_entrance(H,t):
    A = [ns.copy() for ns in H] + [set(t)|{16},{15}]
    for u in t:
        A[u].add(15)
    return A

def evasion(A):
    # Independent retrograde attractor on separate cop-turn and robber-turn states.
    R = range(15)
    N = [ns|{u} for u,ns in enumerate(A)]
    positions = list(combinations_with_replacement(range(len(A)),2))
    index = {C:i for i,C in enumerate(positions)}
    moves = [{index[min(x,y),max(x,y)] for x in N[a] for y in N[b]}
             for a,b in positions]
    win = set()
    queue = deque()
    def mark(state):
        if state not in win:
            win.add(state)
            queue.append(state)
    replies = [N[r] & set(R) for r in R]
    left = [[len(ns) for ns in replies] for C in positions]
    for i,(a,b) in enumerate(positions):
        for r in R:
            if r in N[a] or r in N[b]:
                mark((0,i,r))
            if r == a or r == b:
                mark((1,i,r))
    while queue:
        turn,i,r = queue.popleft()
        if turn == 1:
            for j in moves[i]:  # legal cop moves are reversible
                mark((0,j,r))
        else:
            for s in replies[r]:
                left[i][s] -= 1
                if left[i][s] == 0:
                    mark((1,i,s))
    safe = [sum((0,i,r) not in win for r in R) for i in range(len(positions))]
    return min(safe),max(safe)

for m in reps:
    H = residual(m)
    T = footprints(H)
    assert not any(path_ends(H,S) for S in combinations(range(15),6))
    base = evasion(H)
    assert base[0] > 0
    outcomes = Counter(evasion(with_entrance(H,t)) for t in T)
    print("mask",m,"H safe-start range",base,"one-entrance safe-start ranges:",
          dict(sorted(outcomes.items())))

# Use the ground-set labels of KG(6,2), independently of the difference masks.
pairs = list(combinations(range(1,7),2))
H = [{v for v,Q in enumerate(pairs) if set(P).isdisjoint(Q)} for P in pairs]
T = footprints(H)
stars = [frozenset(u for u,P in enumerate(pairs) if a in P) for a in range(1,7)]
assert len(T) == 6 and set(T) == set(stars)
assert all(not any(path_ends(with_entrance(H,t),S)
                   for S in combinations(range(17),6)) for t in T)
print("KG footprints are precisely the six ground-element stars;",
      "intersection sizes for distinct footprints:",
      dict(Counter(len(s&t) for s,t in combinations(T,2))),
      "repeated footprint:", sorted({len(t) for t in T}))

def completion_sat(k):
    pool = IDPool()
    xs = [[pool.id(('footprint',i,a)) for a in range(6)] for i in range(k)]
    edges = {(i,j):pool.id(('edge',i,j)) for i,j in combinations(range(k),2)}
    clauses = []
    for i,row in enumerate(xs):
        clauses += CardEnc.equals(row, bound=1, vpool=pool).clauses
        incident = [e for ij,e in edges.items() if i in ij]
        # An entrance has one root edge and five residual edges.
        if len(incident) > 1:
            clauses += CardEnc.atmost(incident,bound=1,vpool=pool).clauses
    for u in range(15):
        used = [row[a] for row in xs for a,t in enumerate(stars) if u in t]
        clauses += CardEnc.atmost(used,bound=7-len(H[u]),vpool=pool).clauses
    with Solver(name='g4', bootstrap_with=clauses) as solver:
        sat = solver.solve()
    print("entrances",k,"free entrance-pair edge variables",len(edges),
          "SAT before any P6 blocking:",sat)
    return sat

assert [completion_sat(k) for k in (1,2,7)] == [True,False,False]
```
