```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

clock = monotonic()

def rotation(F):
    s = [{} for _ in range(1 + max(map(max, F)))]
    for a,b,c in F:
        s[a][b], s[b][c], s[c][a] = c,a,b
    R = []
    for t in s:
        w = next(iter(t))
        q = [w]
        while t[q[-1]] != w:
            q.append(t[q[-1]])
        assert len(q) == len(t)
        R.append(q)
    return R

def key(R, root=None):
    D = list(map(len,R))
    if root is None:
        h = Counter(D)
        d = min(h, key=lambda x:(h[x],x))
        roots = [a for a in range(len(R)) if D[a] == d]
    else:
        roots = [root]
    flags = [(D[b],D[q[(j+e)%len(q)]],a,j,e)
             for a in roots for q in (R[a],) for j,b in enumerate(q) for e in (-1,1)]
    pre = min(flags)[:2]
    best = None
    for db,dc,a,j,e in flags:
        if (db,dc) != pre:
            continue
        order,par,ids = [a],[R[a][j]],{a:0}
        code = bytearray()
        for i,v in enumerate(order):
            q = R[v]
            b = q.index(par[i])
            code.append(len(q))
            for z in range(len(q)):
                w = q[(b+e*z)%len(q)]
                if w not in ids:
                    ids[w] = len(order)
                    order.append(w)
                    par.append(v)
                code.append(ids[w])
        if best is None or code < best:
            best = code
    return bytes(best)

def grow(P):
    seen = {}
    for F in P:
        R = rotation(F)
        n = len(R)
        for i,(a,b,c) in enumerate(F):
            T = F[:i]+F[i+1:]+((a,b,n),(b,c,n),(c,a,n))
            seen.setdefault(key(rotation(T)),T)
        for v,q in enumerate(R):
            d = len(q)
            for s in range(3,min(4,d)+1):
                comp = d+2-s
                if comp < s:
                    continue
                for j in range(d):
                    p = (q+q)[j:j+s]
                    if comp == s and p[0] > p[-1]:
                        continue
                    rm = {frozenset((v,x,y)) for x,y in zip(p,p[1:])}
                    T = tuple(f for f in F if frozenset(f) not in rm)
                    T += tuple((n,x,y) for x,y in zip(p,p[1:]))+((v,p[0],n),(v,n,p[-1]))
                    seen.setdefault(key(rotation(T)),T)
    return list(seen.values())

cpairs = tuple(combinations(range(4),2))

@lru_cache(maxsize=16384)
def palette(v):
    x = tuple(4*v+1+c for c in range(4))
    return (x,) + tuple((-x[a],-x[b]) for a,b in cpairs)

@lru_cache(maxsize=16384)
def threshold(q):
    return tuple(tuple(4*w+1+c for c in range(4) if c not in S for w in q)
                 for S in combinations(range(4),min(3,len(q))-1))

@lru_cache(maxsize=16384)
def rainbow(f):
    return tuple((-4*a-1-c,-4*b-1-c) for a,b in combinations(f,2) for c in range(4))

def colors(model,n):
    pos = set(model)
    return [next(c for c in range(4) if 4*v+1+c in pos) for v in range(n)]

def check_expanded(N,F,M,C):
    A = [set(q) for q in N]
    C = C.copy()
    for i in M:
        S = {C[w] for w in F[i]}
        assert len(S) == 3
        for w in F[i]:
            A[w].add(len(C))
        A.append(set(F[i]))
        C.append(6-sum(S))
    assert all(len({C[w] for w in q}) >= min(3,len(q)) for q in A)

def cover(B,F):
    n,m = 1+max(map(max,F)),len(F)
    N = [set() for _ in range(n)]
    I = [[] for _ in range(n)]
    for i,f in enumerate(F):
        for v in f:
            I[v].append(i+1)
            N[v].update(w for w in f if w != v)
    N = [tuple(sorted(q)) for q in N]
    assert sum(map(len,N)) == 2*(3*n-3-len(B)) and m == 2*n-2-len(B)
    base = [(1,)] + [z for v in range(n) for z in palette(v)]
    E = [(a,b) for a,q in enumerate(N) for b in q if a<b]
    proper = [(-4*a-1-c,-4*b-1-c) for a,b in E for c in range(4)]
    dynamic = [z for q in N for z in threshold(q)]
    a,b,c = F[0]
    with Solver(name='g4', bootstrap_with=base+proper+dynamic) as universal:
        # Vertex 0 is pinned; pin a triangle only when compatible with that symmetry.
        if universal.solve():
            C = colors(universal.get_model(),n)
            assert all(len({C[w] for w in f})==3 for f in F)
            check_expanded(N,F,[],C)
            return 1,None
    R = list(range(4*n+1,4*n+1+m))
    G = list(range(4*n+m+1,4*n+m+n+1))
    U = list(range(m+1,m+n+1))
    innercnf = base + [(-r,)+z for r,f in zip(R,F) for z in rainbow(f)]
    innercnf.extend((-g,)+z for g,q in zip(G,N) for z in threshold(q))
    outercnf = [(u,*t) for u,t in zip(U,I)]
    outercnf.extend((-u,-i) for u,t in zip(U,I) for i in t)
    rounds = 0
    with Solver(name='g4',bootstrap_with=outercnf) as outer, Solver(name='g4',bootstrap_with=innercnf) as inner:
        while outer.solve():
            O = set(outer.get_model())
            M = [i for i in range(m) if 1+i in O]
            untouched = [v for v in range(n) if U[v] in O]
            assert set(untouched) == set(range(n))-{v for i in M for v in F[i]}
            sr,sg = [R[i] for i in M],[G[v] for v in untouched]
            if not any(inner.solve(assumptions=row) for row in (R+sg,sr+G,sr+sg)):
                return rounds,M
            C = colors(inner.get_model(),n)
            check_expanded(N,F,M,C)
            block = [1+i for i,f in enumerate(F) if len({C[w] for w in f})<3]
            block.extend(U[v] for v,q in enumerate(N) if len({C[w] for w in q})<min(3,len(q)))
            assert not O.intersection(block)
            outer.add_clause(block)
            rounds += 1
    return rounds,None

P = [((0,1,2),(1,0,3),(0,2,3),(2,1,3))]
for n,cnt in enumerate((1,1,2,5,14,50,233,1249,7595,49566),4):
    if n > 4:
        P = grow(P)
    assert len(P) == cnt,(n,len(P))
    print("generated",n,cnt,"elapsed",round(monotonic()-clock,1),flush=True)

hist, split, boundary = Counter(), Counter(), Counter()
hard = None
for j,F in enumerate(P,1):
    R = rotation(F)
    S = list(map(set,R))
    sep = any(len(S[a]&S[b])>2 for a in range(n) for b in S[a] if a<b)
    seen = set()
    for a,q in enumerate(R):
        if not 4<=len(q)<n-1:
            continue
        code = key(R,a)
        if code in seen:
            continue
        seen.add(code)
        B = tuple(v-(v>a) for v in q)
        T = tuple(tuple(v-(v>a) for v in f) for f in F if a not in f)
        k,M = cover(B,T)
        if M is not None:
            E = sorted({tuple(sorted(e)) for f in T for e in combinations(f,2)})
            print("CANDIDATE outer",B,"core edges",E,"marked faces",[T[i] for i in M],flush=True)
            raise SystemExit
        hist[k] += 1
        split[sep,'cores'] += 1
        split[sep,'marks'] += 1<<len(T)
        boundary[len(B)] += 1
        if hard is None or k>hard[0]:
            hard = k,B,T
    if j%10000==0:
        print("progress",j,"cores",sum(hist.values()),"elapsed",round(monotonic()-clock,1),flush=True)
    if monotonic()-clock>283:
        break
print("parent order",n,"tested parents",j,"of",len(P),"cores",sum(hist.values()),
      "marked instances",sum(split[b,'marks'] for b in (False,True)),
      "split",dict(split),"boundary",sorted(boundary.items()),"universal",hist[1],
      "witness total",sum(k*v for k,v in hist.items()),"hardest",hard,
      "elapsed",round(monotonic()-clock,1),flush=True)
```
