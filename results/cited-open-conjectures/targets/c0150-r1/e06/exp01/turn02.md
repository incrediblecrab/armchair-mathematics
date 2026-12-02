```python
from functools import cache
from itertools import permutations

P = 998244353
ds = range(2, 13)

def node(*children):
    return tuple(sorted(children))

@cache
def order(t):
    return 1 + sum(map(order, t))

types = {1: [()]}
for n in range(2, 6):
    available = [t for k in range(1, n) for t in types[k]]
    def forests(m, start=0):
        if not m:
            yield ()
        else:
            for i in range(start, len(available)):
                t = available[i]
                if order(t) > m:
                    break
                for rest in forests(m-order(t), i):
                    yield (t,) + rest
    types[n] = sorted({node(*f) for f in forests(n-1)})
assert [len(types[i]) for i in range(1, 6)] == [1, 1, 2, 4, 9]

@cache
def rootings(t):
    edges = []
    def build(u, parent):
        v = len(edges)
        edges.append([])
        if parent >= 0:
            edges[v].append(parent)
            edges[parent].append(v)
        for child in u:
            build(child, v)
    build(t, -1)
    def reroot(v, parent):
        return node(*(reroot(w, v) for w in edges[v] if w != parent))
    return frozenset(reroot(v, -1) for v in range(len(edges)))

def hosts(E, M, N, D):
    eem = node(E, E, M)
    A = node(eem, eem, node(N, D))
    B = node(eem, node(E, E, N), node(M, D))
    assert order(A) == order(B) == 25
    return A, B

# Each bin has limb mass 7. Thus |M|=|N|=7-2|E| and |D|=2|E|.
# |E|=3 forces M=N, so the two specified hub-rooted hosts are identical.
hub, allroots = set(), set()
for e in (1, 2):
    assignments = 0
    for E in types[e]:
        for M, N in permutations(types[7-2*e], 2):
            for D in types[2*e]:
                A, B = hosts(E, M, N, D)
                assert rootings(A).isdisjoint(rootings(B))
                hub.add(tuple(sorted((A, B))))
                allroots.update(tuple(sorted((a, b)))
                                for a in rootings(A) for b in rootings(B))
                assignments += 1
    print("limb orders E,M,N,D; ordered assignments:", (e, 7-2*e, 7-2*e, 2*e), assignments)
print("distinct unordered piece pairs: hub, all rootings:", len(hub), len(allroots))
leaf = ()
edge = node(leaf)
path3_end = node(edge)
path3_middle = node(leaf, leaf)
example = hosts(edge, path3_middle, path3_end, node(path3_end))

def run(q):
    inv = [0] + [pow((1-pow(q, j, P)) % P, -1, P) for j in range(1, 63)]
    def L(b):
        assert b[0] == 0 and len(b) <= len(inv)
        return sum(x*y for x,y in zip(b, inv)) % P
    def mul(a, b):
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    c[i+j] += x*y
        return tuple(v % P for v in c)
    def factor(b):
        return (L(b),) + tuple(-v % P for v in b[1:])
    @cache
    def message(t):
        if not t:
            return (0,1)
        return mul(message(t[:-1]), factor(message(t[-1])))
    pieces = {t for pair in allroots for t in pair}
    S = {t:L(message(t)) for t in pieces}
    print("q, rooted host types, zero S:", q, len(pieces), sum(v == 0 for v in S.values()))
    def full(a,b,d,left):
        tail = message(b) if left else mul(message(b),factor(message(leaf)))
        for _ in range(d-1):
            tail = (0,) + factor(tail)
        root = mul(message(a),factor(tail))
        return L(mul(root,factor(message(leaf))) if left else root)

    h = (0,1)
    survivors = {}
    print("d | hub ties | all-root ties | product of squared hub differences")
    for d in ds:
        h = (0,) + factor(h)
        W = [sum(x*inv[j+k] for k,x in enumerate(h)) % P for j in range(26)]
        M = {t:sum(x*y for x,y in zip(message(t),W)) % P for t in pieces}
        def diff(a,b):
            return (S[a]*M[b]-S[b]*M[a]) % P
        prod = 1
        for a,b in hub:
            v = diff(a,b)
            assert v == (full(a,b,d,True)-full(a,b,d,False)) % P
            prod = prod*v*v % P
        survivors[d] = {(a,b) for a,b in allroots if not diff(a,b)}
        print(d, len(hub & survivors[d]), len(survivors[d]), prod)
        if d in (2,12):
            a,b = example
            print("explicit E=edge M=P3-middle N=P3-end D=P4-end; full leaf-at-A,B:",
                  full(a,b,d,True), full(a,b,d,False))
    return survivors

first, second = run(3), run(243)
for d in ds:
    both = first[d] & second[d]
    print("d, ties at both points:", d, len(both))
    for a,b in sorted(both):
        print("requires exact numerator comparison:", a,b)
```
