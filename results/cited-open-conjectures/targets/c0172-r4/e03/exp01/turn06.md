```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

# Certify all markings on unbounded disks assembled along boundary chords.
# A child on xy promises two colors other than t at each endpoint, for
# arbitrary distinct colors on x,y and arbitrary third color t.
start = monotonic()

def rotation(F):
    s = [{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F:
        s[a][b],s[b][c],s[c][a] = c,a,b
    R = []
    for m in s:
        w = next(iter(m))
        q = [w]
        while m[q[-1]] != w:
            q.append(m[q[-1]])
        assert len(q)==len(m)
        R.append(q)
    return R

def key(R,root=None):
    D = list(map(len,R))
    counts = Counter(D)
    sel = min(counts,key=lambda d:(counts[d],d))
    roots = [root] if root is not None else [v for v,d in enumerate(D) if d==sel]
    flags = [(D[w],D[q[(j+h)%len(q)]],v,j,h)
             for v in roots for q in (R[v],) for j,w in enumerate(q) for h in (-1,1)]
    pre = min(flags)[:2]
    best = None
    for db,dc,v,j,h in flags:
        if (db,dc)!=pre: continue
        order,par,ids = [v],[R[v][j]],{v:0}
        code = bytearray()
        for i,a in enumerate(order):
            q = R[a]
            s = q.index(par[i])
            code.append(len(q))
            for z in range(len(q)):
                b = q[(s+h*z)%len(q)]
                if b not in ids:
                    ids[b] = len(order)
                    order.append(b)
                    par.append(a)
                code.append(ids[b])
        if best is None or code<best: best=code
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
                if d+2-s<s: continue
                for j in range(d):
                    p = (q+q)[j:j+s]
                    if d+2-s==s and p[0]>p[-1]: continue
                    rm = {frozenset((v,x,y)) for x,y in zip(p,p[1:])}
                    T = tuple(f for f in F if frozenset(f) not in rm)
                    T += tuple((n,x,y) for x,y in zip(p,p[1:]))+((v,p[0],n),(v,n,p[-1]))
                    seen.setdefault(key(rotation(T)),T)
    return list(seen.values())

def blocks(F):
    R = rotation(F)
    seen = set()
    for a,q in enumerate(R):
        S = set(q)
        if any(len(S.intersection(R[v]))!=2 for v in q): continue
        code = key(R,a)
        if code in seen: continue
        seen.add(code)
        yield tuple(v-(v>a) for v in q),tuple(tuple(v-(v>a) for v in f) for f in F if a not in f)

pairs = tuple(combinations(range(4),2))
def x(v,c): return 1+4*v+c

@lru_cache(maxsize=16384)
def palette(v):
    return [tuple(x(v,c) for c in range(4))]+[(-x(v,c),-x(v,d)) for c,d in pairs]

@lru_cache(maxsize=16384)
def rain(f):
    return [(-x(a,c),-x(b,c)) for a,b in combinations(f,2) for c in range(4)]

@lru_cache(maxsize=16384)
def good(q):
    return [tuple(x(w,c) for c in range(4) if c not in S for w in q)
            for S in combinations(range(4),min(3,len(q))-1)]

def modelcolors(s,n):
    pos = set(s.get_model())
    return [next(c for c in range(4) if x(v,c) in pos) for v in range(n)]

def templates(B,F):
    n,m,b = 1+max(map(max,F)),len(F),len(B)
    N = [set() for _ in range(n)]
    for f in F:
        for v in f: N[v].update(w for w in f if w!=v)
    N = [tuple(sorted(q)) for q in N]
    E = [(v,B[(j+1)%b]) for j,v in enumerate(B)]
    J = []
    for v,w in E:
        inds = [i for i,f in enumerate(F) if v in f and w in f]
        assert len(inds)==1
        J.append(inds[0])
    # Bits 1..m mark a face. Bits m+1..m+b attach a non-bare child.
    triggers = [[1+i for i,f in enumerate(F) if v in f]+
                [1+m+j for j,e in enumerate(E) if v in e] for v in range(n)]
    U = [1+m+b+v for v in range(n)]
    R = [1+4*n+i for i in range(m)]
    G = [1+4*n+m+v for v in range(n)]
    innercnf = [cl for v in range(n) for cl in palette(v)]
    innercnf.extend((-r,)+cl for r,f in zip(R,F) for cl in rain(f))
    innercnf.extend((-g,)+cl for g,q in zip(G,N) for cl in good(q))
    outercnf = [(u,*t) for u,t in zip(U,triggers)]
    outercnf.extend((-u,-i) for u,t in zip(U,triggers) for i in t)
    # A universal unrooted witness can be renamed at any rainbow root.
    with Solver(name='g4',bootstrap_with=innercnf) as inner:
        if inner.solve(assumptions=[x(0,0)]+R+G):
            C = modelcolors(inner,n)
            assert all(len({C[v] for v in f})==3 for f in F)
            assert all(len({C[w] for w in q})>=min(3,len(q)) for q in N)
            return True,1,None
        total = 0
        for root in range(-1,b):
            exc = set() if root<0 else set(E[root])
            need = [v for v in range(n) if v not in exc]
            pins = [x(0,0)]
            if root>=0:
                v,w=E[root]
                z,=set(F[J[root]])-exc
                pins=[x(v,0),x(w,1),x(z,2)] # excluded parent color is 3
            with Solver(name='g4',bootstrap_with=outercnf) as outer:
                if root>=0: outer.add_clause([-(m+1+root)])
                while outer.solve():
                    O=set(outer.get_model())
                    M=[i for i in range(m) if 1+i in O]
                    A=[j for j in range(b) if 1+m+j in O]
                    untouched=[v for v in need if U[v] in O]
                    faces=set(M)|{J[j] for j in A}
                    sr=[R[i] for i in sorted(faces)]
                    sg=[G[v] for v in untouched]
                    if not any(inner.solve(assumptions=pins+t) for t in
                               (R+sg,sr+[G[v] for v in need],sr+sg)):
                        return False,total,(root,M,A)
                    C=modelcolors(inner,n)
                    bad={i for i,f in enumerate(F) if len({C[w] for w in f})<3}
                    blocked=([1+i for i in bad]+[1+m+j for j in range(b) if J[j] in bad]+
                             [U[v] for v in need if len({C[w] for w in N[v]})<min(3,len(N[v]))])
                    assert not O.intersection(blocked)
                    if root>=0: assert (C[v],C[w],C[z])==(0,1,2)
                    assert not bad.intersection(faces)
                    assert all(len({C[w] for w in N[v]})>=min(3,len(N[v])) for v in untouched)
                    outer.add_clause(blocked)
                    total+=1
        return True,total,None

P=[((0,1,2),(1,0,3),(0,2,3),(2,1,3))]
for n,cnt in enumerate((1,1,2,5,14,50,233,1249,7595),4):
    if n>4: P=grow(P)
    assert len(P)==cnt
    hist=Counter()
    nc=nm=wc=mx=0
    failed=None
    for j,F in enumerate(P,1):
        for B,T in blocks(F):
            ok,k,why=templates(B,T)
            hist[ok,len(B)]+=1
            if ok:
                b,m=len(B),len(T)
                nc+=1
                nm+=(1<<(m+b))+b*(1<<(m+b-1))
                wc+=k
                mx=max(mx,k)
            elif failed is None:
                failed=(B,T,why)
        if monotonic()-start>276: break
    print("core order",n-1,"parents",j,"of",cnt,"templates",sorted(hist.items()),
          "successful blocks",nc,"certified mask/root choices",nm,"witnesses",wc,
          "maximum witnesses",mx,"first failed sufficient condition",failed,
          "elapsed",round(monotonic()-start,1),flush=True)
    if j<cnt or monotonic()-start>265: break
```
