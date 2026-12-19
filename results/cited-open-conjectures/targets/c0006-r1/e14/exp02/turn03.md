```python
from itertools import combinations
from collections import defaultdict, deque

bits = "000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111101010010001111111111000101111111111101011110111110000000111111000111111111000011111110111111111001111111000011110001111001010010101010000000"
W = tuple(range(1, 23))
red = {e for e, v in zip(combinations(W, 2), bits, strict=True) if v == "1"}
red |= {(a+22, b+22) for a, b in red}
U = set(range(1, 45))

def clause(s):
    assert tuple(sorted(set(s))) == s
    if len(s) == 9:
        edges = [*zip(s, s[1:]), (s[0], s[-1])]
        sign = 1  # at least one crossing edge must be blue
    else:
        assert len(s) == 6
        a,b,c,d,e,f = s
        edges = [(a,f),(b,f),(b,e),(c,e),(c,d)]
        sign = -1
    lits = []
    for i,j in edges:
        if i <= 22 < j:
            lits.append(sign * ((i-1)*22 + j-22))
        else:
            assert ((i,j) in red) == (sign == 1)
    assert 1 <= len(lits) <= 2
    return tuple(lits)

def paths(V):
    P = [{}, {(a,a):(a,) for a in V}]
    for t in range(2, 7):
        T = {}
        for (a,b), s in P[-1].items():
            for d in V:
                if (b,d) in red and (a,d) not in T:
                    T[a,d] = s+(d,)
        P.append(T)
    assert not P[6]
    return P

def make(deleted):
    L = tuple(i for i in W if i != deleted)
    H = tuple(i+22 for i in W if i+22 != deleted)
    P, Q = paths(L), paths(H)
    clauses = {}
    def add(s):
        key = tuple(sorted(clause(s)))
        clauses.setdefault(key, s)
    for t in (4,5):
        for lp in P[t].values():
            for hp in Q[9-t].values():
                add(lp + hp)
    def tails(V):
        for b,c,d,e in combinations(V, 4):
            if (b,e) not in red and (c,e) not in red and (c,d) not in red:
                yield b,c,d,e
    tail5 = {}
    for b,c,d,e in tails(H):
        for f in H:
            if e < f and (b,f) not in red:
                tail5.setdefault(f, (b,c,d,e,f))
    for f,s in tail5.items():
        for a in L:
            add((a,)+s)
    tail4 = {}
    for s in tails(L):
        tail4.setdefault(s[0], s)
    for b,s in tail4.items():
        for a in L:
            if a < b:
                for f in H:
                    add((a,)+s+(f,))
    return clauses

def propagate(clauses):
    adj = defaultdict(list)
    why = {}
    for lits,s in clauses.items():
        if len(lits) == 1:
            why[lits[0]] = (None,s)
        else:
            x,y = lits
            adj[-x].append((y,s))
            adj[-y].append((x,s))
    queue = deque(why)
    while queue:
        x = queue.popleft()
        for y,s in adj[x]:
            if y in why:
                continue
            why[y] = (x,s)
            if -y in why:
                core = set()
                for z in (y,-y):
                    while z is not None:
                        z,reason = why[z]
                        core.add(reason)
                return tuple(sorted(core)), why
            queue.append(y)
    return None, why

remaining = U.copy()
untested = [0,2,19,21,24,41,43] + sorted(U)
for v in dict.fromkeys(untested):
    if v and v not in remaining:
        continue
    clauses = make(v)
    cert, forced = propagate(clauses)
    if cert is None:
        print("No unit contradiction for", v, "forced blue/red:",
              sum(z>0 for z in forced), sum(z<0 for z in forced), flush=True)
        continue
    assert all(v not in s for s in cert)
    assert propagate({tuple(sorted(clause(s))):s for s in cert})[0] is not None
    covered = remaining.difference(*cert)
    remaining -= covered
    print("New deletions excluded:", sorted(covered), "by tuples:", cert, flush=True)
    if not remaining:
        break
print("Still open after these proofs:", sorted(remaining))
print("Still open including turn 1:", sorted(remaining & {2,19,21,24,41,43}))
```
