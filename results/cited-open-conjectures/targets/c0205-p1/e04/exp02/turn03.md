```python
from itertools import combinations, permutations, product
from collections import Counter, deque

def bm(vs):
    return sum(1 << v for v in vs)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def reach(rows, allowed, start):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def path(rows, allowed, a, b):
    parent = {a: None}
    q = deque([a])
    while q:
        u = q.popleft()
        if u == b:
            P = []
            while u is not None:
                P.append(u)
                u = parent[u]
            return P[::-1]
        for v in bits(rows[u] & allowed):
            if v not in parent:
                parent[v] = u
                q.append(v)
    raise AssertionError("exterior path absent")

# Project to one cap: all 18 directions incident with its three interior
# vertices. Each interior has four host neighbours, so a degree-valid
# assignment can omit at most one incident direction at each interior.
F = (0,1,2)
I = (3,4,5)
A = sorted(set(permutations(I,2)) |
           {(u,v) for j,p in enumerate(F) for h,x in enumerate(I) if j!=h
            for u,v in [(p,x),(x,p)]})
hist = Counter()
for d in range(4):
    for missing in combinations(A,d):
        if any(sum(x in e for e in missing)>1 for x in I):
            continue
        E = set(A)-set(missing)
        row = [bm(v for u,v in E if u==x) for x in F+I]
        rev = [bm(u for u,v in E if v==x) for x in F+I]
        if not all(reach(R,bm((*I,p)),p)==bm((*I,p)) for p in F for R in [row,rev]):
            continue
        # Necessary restriction only: the exterior must still make the
        # port end heavy. Here we require just the interior end to be heavy.
        eligible = []
        for j,p in enumerate(F):
            x,y = (v for h,v in enumerate(I) if h!=j)
            for x,y in [(x,y),(y,x)]:
                if (x,p) in E and (y,p) not in E and row[x].bit_count()==4:
                    eligible.append((x,p))
                if (p,x) in E and (p,y) not in E and rev[x].bit_count()==4:
                    eligible.append((p,x))
        if eligible:
            h = sum(row[x].bit_count()==4 and rev[y].bit_count()==4
                    for x,y in permutations(I,2) if (x,y) in E)
            hist[h] += 1
print("cap masks passing the local tests and having an eligible port;",
      "histogram by number of heavy interior arcs",sorted(hist.items()))
assert min(hist)>=2

faces = [(0,2,4),(0,3,5),(1,2,5)]
best = [
    [3204,28,290,2578,194,523,404,336,197,3104,2593,1544],
    [3328,24584,4208,563,194,9728,400,337,197,3080,2592,1545,24612,20482,12294]
]
for rows in best:
    n = len(rows)
    V = (1<<n)-1
    caps = [(f,tuple(range(6+3*i,9+3*i))) for i,f in enumerate(faces[:(n-6)//3])]
    host = set()
    for pairs in [[(0,1),(2,3),(4,5)]]+[list(zip(f,b)) for f,b in caps]:
        for P,Q in permutations(pairs,2):
            host.update(product(P,Q))
    E = {(u,v) for u,R in enumerate(rows) for v in bits(R)}
    assert E<=host
    rev = [bm(u for u,v in E if v==x) for x in range(n)]
    assert all(min(R.bit_count(),T.bit_count())>=3 and max(R.bit_count(),T.bit_count())>3
               for R,T in zip(rows,rev))
    dels = [bm(t) for d in range(3) for t in combinations(range(n),d)]
    for S in dels:
        L = V^S
        root = next(bits(L))
        assert reach(rows,L,root)==reach(rev,L,root)==L
    heavy = {(u,v) for u,v in E if rows[u].bit_count()>3 and rev[v].bit_count()>3}
    W = {}
    for u,v in sorted(E):
        R = rows.copy()
        R[u] ^= 1<<v
        for S in dels:
            if S & ((1<<u)|(1<<v)):
                continue
            X = reach(R,V^S,u)
            if not (X>>v)&1:
                exits = {(a,b) for a,b in E if X>>a&1 and not (S|X)>>b&1}
                assert exits=={(u,v)}
                W[u,v] = (tuple(bits(S)),tuple(bits(X)))
                break
    rem = E-W.keys()
    assert rem<=heavy
    direct = set()
    internal = set()
    triples = {}
    for f,b in caps:
        for i,p in enumerate(f):
            for x,y in permutations([v for j,v in enumerate(b) if j!=i]):
                for e,alt in [((p,x),(p,y)),((x,p),(y,p))]:
                    if e in heavy and alt not in E:
                        direct.add(e)
        for i,j in permutations(range(3),2):
            x,y = b[i],b[j]
            if (x,y) not in heavy:
                continue
            k = 3-i-j
            # Third replacement: opposite port of y to opposite port of x,
            # through the exterior avoiding the common port.
            ext = path(rows,V^bm((*b,f[k])),f[j],f[i])
            T = [[x,b[k],y],[x,f[k],y],[x,*ext,y]]
            assert all(all(e in E and e!=(x,y) for e in zip(P,P[1:])) for P in T)
            assert all(set(P[1:-1]).isdisjoint(Q[1:-1]) for P,Q in combinations(T,2))
            triples[x,y] = T
            internal.add((x,y))
    assert internal<=rem and direct<=W.keys()
    core = {(u,v) for u,v in E if max(u,v)<6}
    print("order",n,"passed",len(dels),"deletions; arcs/critical/heavy",
          (len(E),len(W),len(heavy)),"direct port",sorted(direct),
          "other critical heavy",sorted((heavy&W.keys())-direct))
    print("removable central / interface / internal",len(rem&core),
          len(rem-core-internal),len(internal))
    print("central sole-exit witnesses (arc: (S,X))",
          {e:W[e] for e in sorted(core&heavy&W.keys())})
    e = min(triples)
    print("explicit replacement triple for",e,triples[e])
```
