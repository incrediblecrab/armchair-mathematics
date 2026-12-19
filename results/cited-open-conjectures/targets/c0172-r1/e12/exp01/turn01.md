```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction
from random import Random
from pysat.solvers import Solver

rng = Random(140408)
C = range(4)
perms = list(permutations(C))

def edges(f):
    return [tuple(sorted(e)) for e in combinations(f, 2)]

def disk(F, N):
    if len(set(tuple(sorted(f)) for f in F)) != len(F):
        return False
    E = Counter()
    links = [defaultdict(set) for _ in range(N)]
    for f in F:
        if len(set(f)) != 3:
            return False
        E.update(edges(f))
        for i, v in enumerate(f):
            a, b = f[i-1], f[i-2]
            links[v][a].add(b)
            links[v][b].add(a)
    if N - len(E) + len(F) != 1 or max(E.values()) > 2:
        return False
    def connected(g):
        if not g:
            return False
        seen = set()
        todo = [next(iter(g))]
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(g[x] - seen)
        return len(seen) == len(g)
    rim = defaultdict(set)
    for (a,b), m in E.items():
        if m == 1:
            rim[a].add(b)
            rim[b].add(a)
    if not connected(rim) or any(len(s) != 2 for s in rim.values()):
        return False
    for v, g in enumerate(links):
        ds = [len(s) for s in g.values()]
        if not connected(g) or max(ds) > 2 or ds.count(1) != 2*(v in rim):
            return False
    return True

@lru_cache(None)
def triang(a, b):
    if b-a < 2:
        return ((),)
    return tuple(L+R+((a,i,b),) for i in range(a+1,b)
                 for L in triang(a,i) for R in triang(i,b))

@lru_cache(None)
def rows(k):
    def gen(w):
        if len(w) == k:
            if w[-1] != w[0]:
                yield w
        else:
            for x in range(min(4,max(w)+2)):
                if x != w[-1]:
                    yield from gen(w+(x,))
    return tuple(gen((0,)))

@lru_cache(None)
def caps(k):
    # All polygon triangulations, then a wheel. In the wheel k denotes its hub.
    ret = []
    for T in triang(0,k-1):
        ids = tuple(i for i,w in enumerate(rows(k))
                    if all(len({w[a],w[b],w[c]}) == 3 for a,b,c in T))
        ret.append((T,ids))
    ret.append((tuple((i,(i+1)%k,k) for i in range(k)),
                tuple(i for i,w in enumerate(rows(k)) if len(set(w)) < 4)))
    return ret

def strip(W, off, k, closed):
    A = [0]*len(W)
    for i,u in enumerate(W):
        if (closed or 0 < i < len(W)-1) and W[i-1] == W[(i+1)%len(W)]:
            A[i] = 1
        if not closed and i in (0,len(W)-1) and W.count(u) == 1:
            # Bias toward degree-three or larger endpoints without mandating it.
            A[i] = rng.randrange(2)
    rem = k-(not closed)-sum(A)
    if rem < 0:
        return None
    for _ in range(rem):
        A[rng.randrange(len(W))] += 1
    F = []
    j = 0
    for i,u in enumerate(W):
        for _ in range(A[i]):
            F.append((u,off+j%k,off+(j+1)%k))
            j += 1
        if closed or i+1 < len(W):
            F.append((u,W[(i+1)%len(W)],off+j%k))
    return F

def make(n):
    c = rng.choice([3,3,4,4,5])
    W = [list(range(c)), [0]+list(range(c-1,0,-1))]
    deg = [2]*c
    for v in range(c,n):
        w = rng.choice(W)
        if rng.random() < .58:
            mx = max(deg[u] for u in w)
            j = rng.choice([i for i,u in enumerate(w) if deg[u] == mx])
        else:
            j = rng.randrange(len(w))
        u = w[j]
        deg[u] += 1
        deg.append(1)
        w[j+1:j+1] = [v,u]
    D = sum(max(0,3-d) for d in deg)
    if D < n+2:
        return
    I, O = W
    paths = []
    for j in range(len(O)):
        for t in range(1,len(O)):
            P = [O[(j+h)%len(O)] for h in range(t+1)]
            if len(set(P)) != len(P):
                break
            paths.append((j,t))
    j,t = rng.choice(paths)
    X = [O[(j+t+h)%len(O)] for h in range(len(O)-t+1)]
    p,q = rng.randint(3,6),rng.randint(3,6)
    A,B = strip(I,n,p,True),strip(X,n+p,q,False)
    if A is None or B is None:
        return
    F = A+B
    N = n+p+q
    fans = [(s,s+i,s+i+1) for s,k in ((n,p),(n+p,q)) for i in range(1,k-1)]
    if not disk(F+fans,N):
        return
    nb = [set() for _ in range(N)]
    for f in F+fans:
        for a,b in edges(f):
            nb[a].add(b)
            nb[b].add(a)
    if min(map(len,nb[:n])) < 3 or sum(len(s & set(range(n))) for s in nb[:n]) != 2*n:
        return
    return c,D,I,X,p,q,F,nb

def var(v,x):
    return 4*v+x+1

def clauses(nb, targets):
    cnf = []
    for v in range(len(nb)):
        cnf.append([var(v,x) for x in C])
        cnf.extend([-var(v,x),-var(v,y)] for x,y in combinations(C,2))
    for v in targets:
        d = min(3,len(nb[v]))
        if d < 2:
            continue
        for forbidden in combinations(C,d-1):
            cnf.append([var(u,x) for u in nb[v] for x in C if x not in forbidden])
    return cnf

@lru_cache(None)
def assumptions(off,w,relative):
    words = sorted({tuple(s[x] for x in w) for s in perms}) if relative else [w]
    return [[var(off+i,x) for i,x in enumerate(z)] for z in words]

def expand(n,p,q,F,ip,iq):
    T = list(F)
    N = n+p+q
    for off,k,idx in ((n,p,ip),(n+p,q,iq)):
        cap = caps(k)[idx][0]
        T.extend(tuple(off+x if x<k else N for x in f) for f in cap)
        N += int(any(k in f for f in cap))
    assert disk(T,N)
    marked = [i for i,f in enumerate(T) if min(f) >= n]
    assert set().union(*(set(T[i]) for i in marked)) == set(range(n,N))
    nb = [set() for _ in range(N+len(marked))]
    for f in T:
        for a,b in edges(f):
            nb[a].add(b)
            nb[b].add(a)
    for j,i in enumerate(marked,N):
        nb[j].update(T[i])
        for v in T[i]:
            nb[v].add(j)
    return T,marked,nb

def direct(n,p,q,F,ip,iq):
    T,M,nb = expand(n,p,q,F,ip,iq)
    with Solver(name='g3',bootstrap_with=clauses(nb,range(len(nb)))) as S:
        ok = S.solve()
        if ok:
            m = set(S.get_model())
            w = tuple(next(x for x in C if var(v,x) in m) for v in range(len(nb)))
            assert all(len({w[u] for u in ns}) >= min(3,len(ns)) for ns in nb)
        else:
            w = None
    return T,M,w

counts = Counter()
byorder = Counter()
bydef = Counter()
worst = None
cross_example = None
seen = set()
for trial in range(100000):
    n = 8+counts['geometries']%3
    g = make(n)
    if not g:
        continue
    c,D,I,X,p,q,F,nb = g
    key = (n,p,q,tuple(sorted(tuple(sorted(f)) for f in F)))
    if key in seen:
        continue
    seen.add(key)
    counts['geometries'] += 1
    byorder[n] += 1
    bydef[D] += 1
    J = []
    with Solver(name='g3',bootstrap_with=clauses(nb,range(n))) as S:
        for w in rows(p):
            a = assumptions(n,w,False)[0]
            mask = 0
            for j,z in enumerate(rows(q)):
                for h,b in enumerate(assumptions(n+p,z,True)):
                    if S.solve(assumptions=a+b):
                        mask |= 1<<j
                        counts['needed_nonidentity_alignment'] += int(h>0)
                        break
            J.append(mask)
    cols = 0
    for m in J:
        cols |= m
    live = sum(bool(m) for m in J)
    total = len(J)*len(rows(q))
    good = sum(m.bit_count() for m in J)
    cross = live*cols.bit_count()-good
    counts.update(row_pairs=total,joinable=good,cross_bad=cross,
                  geometries_with_cross_bad=int(cross>0))
    if cross and cross_example is None:
        i,j = next((i,j) for i,m in enumerate(J) if m for j in range(len(rows(q)))
                   if (cols & ~m) >> j & 1)
        cross_example = (n,D,I,X,p,q,F,rows(p)[i],rows(q)[j],cross)
    Bm = [sum(1<<j for j in ids) for T,ids in caps(q)]
    for ip,(_,ii) in enumerate(caps(p)):
        for iq,b in enumerate(Bm):
            cnt = sum((J[i]&b).bit_count() for i in ii)
            den = len(ii)*b.bit_count()
            counts['cap_assemblies'] += 1
            if not cnt:
                T,M,w = direct(n,p,q,F,ip,iq)
                print('EMPTY JOIN',n,'bounded faces',T,'center indices',M,
                      'unrestricted expanded SAT witness',w,flush=True)
                assert w is None
                raise SystemExit
            if worst is None or cnt*worst[1] < worst[0]*den:
                worst = (cnt,den,n,D,I,X,p,q,F,ip,iq)
    if counts['geometries'] == 180:
        break
print('geometry orders',dict(byorder),'deficits',dict(bydef),'counts',dict(counts))
print('first individually live but jointly impossible orbit pair',cross_example)
if worst:
    cnt,den,n,D,I,X,p,q,F,ip,iq = worst
    T,M,w = direct(n,p,q,F,ip,iq)
    print('sparsest cap join',cnt,den,str(Fraction(cnt,den)),'core',n,'D',D,
          'inner walk',I,'outer active walk',X,'cap sizes',p,q)
    print('bounded faces',T,'center indices',M,'expanded witness',''.join(map(str,w)))
```
