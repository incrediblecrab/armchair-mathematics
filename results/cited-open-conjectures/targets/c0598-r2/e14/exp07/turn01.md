```python
from itertools import combinations
from collections import Counter, defaultdict

# Mask pair (F,X): full edge orbits F, crossed matching orbits X,
# straight matchings elsewhere. Lift vertex 2*v+s is sheet s over v.
E = []
def edge(u, v, j):
    E.append((min(u, v), max(u, v), j))

for i in range(6):
    edge(i, (i+1) % 6, i % 3)
for i, (start, size) in enumerate(((6, 5), (11, 6), (17, 2))):
    for a in range(size):
        v = start+a
        if i < 2:
            edge(v, start+(a+1) % size, 3+i)
        for b in range(2):
            edge(v, i+3*b, 5+i if i < 2 else 7+(a ^ b))
            edge(v, 19+b, 9+i if i < 2 else 11+(a ^ b))

assert len(E) == len({(u,v) for u,v,j in E}) == 69
A = [0]*21
J = {}
for u,v,j in E:
    A[u] |= 1 << v
    A[v] |= 1 << u
    J[u,v] = J[v,u] = j

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def component(adj, start, allowed):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        new = adj[b.bit_length()-1] & allowed & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

holes = Counter()
constraints = {4:set(), 6:set()}
for n in (4,6):
    for vs in combinations(range(21), n):
        m = sum(1 << v for v in vs)
        if not all((A[v] & m).bit_count() == 2 for v in vs):
            continue
        if component(A, vs[0], m) != m:
            continue
        support = parity = 0
        for v in vs:
            for w in bits(A[v] & m):
                if v < w:
                    b = 1 << J[v,w]
                    support |= b
                    parity ^= b
        constraints[n].add((support,parity))
        holes[n] += 1

def switching_rows(F):
    # Two sign assignments differ by sheet swaps iff their difference
    # sums to zero on every fundamental cycle of the matching-edge graph.
    path = [None]*21
    for root in range(21):
        if path[root] is not None:
            continue
        path[root] = 0
        stack = [root]
        while stack:
            v = stack.pop()
            for w in bits(A[v]):
                b = 1 << J[v,w]
                if not F & b and path[w] is None:
                    path[w] = path[v] ^ b
                    stack.append(w)
    return sorted({path[u] ^ path[v] ^ (1 << j)
                   for u,v,j in E if not (F >> j) & 1} - {0})

def lift(F,X):
    adj = [0]*42
    for u,v,j in E:
        for s in (0,1):
            for t in (0,1):
                if (F >> j) & 1 or (s ^ t) == ((X >> j) & 1):
                    a,b = 2*u+s, 2*v+t
                    adj[a] |= 1 << b
                    adj[b] |= 1 << a
    return adj

def induced_p6(adj):
    # Ban actual lift vertices and their chords, never whole fibers.
    def extend(path, ban):
        v = path[-1]
        for w in bits(adj[v] & ~ban):
            nxt = path+(w,)
            if len(nxt) == 6:
                return nxt
            found = extend(nxt, ban | adj[v] | (1 << w))
            if found:
                return found
    # Global sheet exchange, S-cycle rotations, and the specified
    # simultaneous half-turn/pair swap give these seven vertex orbits.
    for v in (0,1,2,6,11,17,19):
        found = extend((2*v,), 1 << (2*v))
        if found:
            assert len(set(found)) == 6
            assert all(bool(adj[a] & (1 << b)) == (j == i+1)
                       for i,a in enumerate(found)
                       for j,b in enumerate(found) if i < j)
            return found

ALL = (1 << 13)-1
six_types = {s for s,p in constraints[6]}
all_constraints = constraints[4] | constraints[6]
counts = defaultdict(Counter)
good = []
examples = {}
for F in range(ALL+1):
    kind = 'mixed' if 0 < F < ALL else ('full' if F else 'matching')
    c = counts[kind]
    M = ALL ^ F
    c['total'] += 1 << M.bit_count()
    if any((s & F) not in (0,s) for s in six_types):
        continue
    c['type_ok'] += 1 << M.bit_count()
    checks = {p for s,p in all_constraints if not s & F and p}
    rows = switching_rows(F)
    groups = {}
    X = M
    while True:
        if not any((p & X).bit_count() & 1 for p in checks):
            key = tuple((p & X).bit_count() & 1 for p in rows)
            rep, n = groups.get(key, (X,0))
            groups[key] = (min(rep,X), n+1)
        if not X:
            break
        X = (X-1) & M
    for X,n in groups.values():
        c['cycle_ok'] += n
        c['cycle_classes'] += 1
        adj = lift(F,X)
        if component(adj, 0, (1 << 42)-1).bit_count() != 42:
            c['disconnected'] += n
            continue
        c['connected'] += n
        q = induced_p6(adj)
        if q:
            c['has_P6'] += n
            examples.setdefault(kind, (F,X,q))
        else:
            c['P6_free'] += n
            c['P6_free_classes'] += 1
            good.append((F,X,n))

assert sum(c['total'] for c in counts.values()) == 3**13
print('induced holes:', dict(holes), 'distinct (support,parity):',
      {k:len(v) for k,v in constraints.items()})
for k,c in counts.items():
    print(k, dict(c))
print('sample P6 witnesses (F,X,lift vertices):', examples)
print('P6-free connected switching representatives (F,X,multiplicity):',
      len(good), sorted(good)[:150])
```
