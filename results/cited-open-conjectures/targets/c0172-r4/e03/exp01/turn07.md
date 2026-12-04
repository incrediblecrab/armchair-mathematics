```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

start = monotonic()

def rotation(F):
    s = [{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F:
        s[a][b],s[b][c],s[c][a] = c,a,b
    R = []
    for t in s:
        w = next(iter(t))
        q = [w]
        while t[q[-1]] != w:
            q.append(t[q[-1]])
        assert len(q)==len(t)
        R.append(q)
    return R

def key(R,vertex=None,face=None):
    D = list(map(len,R))
    if face is not None:
        a,b,c = face
        flags = [(a,b,c),(b,c,a),(c,a,b),(b,a,c),(a,c,b),(c,b,a)]
        flags = [(v,R[v].index(w),1 if R[v][(R[v].index(w)+1)%D[v]]==z else -1)
                 for v,w,z in flags]
    else:
        cnt = Counter(D)
        d = min(cnt,key=lambda k:(cnt[k],k))
        roots = [vertex] if vertex is not None else [v for v in range(len(R)) if D[v]==d]
        flags = [(a,j,h) for a in roots for j in range(D[a]) for h in (-1,1)]
    flags = [(D[a],D[R[a][j]],D[R[a][(j+h)%D[a]]],a,j,h) for a,j,h in flags]
    pre = min(flags)[:3]
    best = None
    for da,db,dc,a,j,h in flags:
        if (da,db,dc)!=pre: continue
        order,par,ids = [a],[R[a][j]],{a:0}
        code = bytearray()
        for i,v in enumerate(order):
            q = R[v]
            b = q.index(par[i])
            code.append(len(q))
            for z in range(len(q)):
                w = q[(b+h*z)%len(q)]
                if w not in ids:
                    ids[w] = len(order)
                    order.append(w)
                    par.append(v)
                code.append(ids[w])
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
                    p=(q+q)[j:j+s]
                    if d+2-s==s and p[0]>p[-1]: continue
                    rm={frozenset((v,x,y)) for x,y in zip(p,p[1:])}
                    T=tuple(f for f in F if frozenset(f) not in rm)
                    T+=tuple((n,x,y) for x,y in zip(p,p[1:]))+((v,p[0],n),(v,n,p[-1]))
                    seen.setdefault(key(rotation(T)),T)
    return list(seen.values())

pairs = tuple(combinations(range(4),2))
def x(v,c): return 1+4*v+c

@lru_cache(maxsize=16384)
def palette(v):
    return [tuple(x(v,c) for c in range(4))]+[(-x(v,c),-x(v,d)) for c,d in pairs]

@lru_cache(maxsize=16384)
def rainbow(f):
    return [(-x(a,c),-x(b,c)) for a,b in combinations(f,2) for c in range(4)]

@lru_cache(maxsize=16384)
def dynamic(q):
    return [tuple(x(w,c) for c in range(4) if c not in S for w in q)
            for S in combinations(range(4),min(3,len(q))-1)]

def modelcolors(s,n):
    pos=set(s.get_model())
    return [next(c for c in range(4) if x(v,c) in pos) for v in range(n)]

def templates(B,F,patch):
    # A nonempty triangular patch must have a rainbow boundary and satisfy
    # every vertex, including all three boundary vertices, without outside help.
    n,m,b=1+max(map(max,F)),len(F),len(B)
    N=[set() for _ in range(n)]
    for f in F:
        for v in f: N[v].update(w for w in f if w!=v)
    N=[tuple(sorted(q)) for q in N]
    assert m==2*n-2-b
    if patch: assert b==3 and min(len(N[v]) for v in B)>=3
    edges=[] if patch else list(zip(B,B[1:]+B[:1]))
    J=[]
    for v,w in edges:
        j,=[i for i,f in enumerate(F) if v in f and w in f]
        J.append(j)
    L=m+len(edges)
    triggers=[[1+i for i,f in enumerate(F) if v in f]+
              [1+m+j for j,e in enumerate(edges) if v in e] for v in range(n)]
    U=[1+L+v for v in range(n)]
    R=[1+4*n+i for i in range(m)]
    G=[1+4*n+m+v for v in range(n)]
    icnf=[cl for v in range(n) for cl in palette(v)]
    icnf.extend((-r,)+cl for r,f in zip(R,F) for cl in rainbow(f))
    icnf.extend((-g,)+cl for g,q in zip(G,N) for cl in dynamic(q))
    ocnf=[(u,*t) for u,t in zip(U,triggers)]
    ocnf.extend((-u,-i) for u,t in zip(U,triggers) for i in t)
    pins0=[x(v,c) for c,v in enumerate(B)] if patch else [x(0,0)]
    with Solver(name='g4',bootstrap_with=icnf) as inner:
        if inner.solve(assumptions=pins0+R+G):
            C=modelcolors(inner,n)
            assert all(len({C[v] for v in f})==3 for f in F)
            assert all(len({C[w] for w in q})>=min(3,len(q)) for q in N)
            if patch: assert [C[v] for v in B]==[0,1,2]
            return 1,None
        total=0
        for root in range(-1,len(edges)):
            exc=set() if root<0 else set(edges[root])
            need=[v for v in range(n) if v not in exc]
            pins=pins0
            if root>=0:
                a,b0=edges[root]
                z,=set(F[J[root]])-exc
                pins=[x(a,0),x(b0,1),x(z,2)]
            with Solver(name='g4',bootstrap_with=ocnf) as outer:
                if root>=0: outer.add_clause([-(m+1+root)])
                while outer.solve():
                    O=set(outer.get_model())
                    M=[i for i in range(m) if 1+i in O]
                    A=[j for j in range(len(edges)) if 1+m+j in O]
                    touched={v for i in M for v in F[i]}|{v for j in A for v in edges[j]}
                    untouched=[v for v in need if U[v] in O]
                    assert set(untouched)==set(need)-touched
                    req=set(M)|{J[j] for j in A}
                    sr,sg=[R[i] for i in sorted(req)],[G[v] for v in untouched]
                    if not any(inner.solve(assumptions=pins+t) for t in
                               (R+sg,sr+[G[v] for v in need],sr+sg)):
                        return total,(root,M,A)
                    C=modelcolors(inner,n)
                    if patch: assert [C[v] for v in B]==[0,1,2]
                    if root>=0: assert (C[a],C[b0],C[z])==(0,1,2)
                    bad={i for i,f in enumerate(F) if len({C[w] for w in f})<3}
                    vbad=[v for v in need if len({C[w] for w in N[v]})<min(3,len(N[v]))]
                    assert not (bad&req) and not (set(vbad)&set(untouched))
                    block=[1+i for i in bad]+[1+m+j for j in range(len(edges)) if J[j] in bad]
                    block += [U[v] for v in vbad]
                    assert not O.intersection(block)
                    outer.add_clause(block)
                    total+=1
        return total,None

P=[((0,1,2),(1,0,3),(0,2,3),(2,1,3))]
for n,cnt in enumerate((1,1,2,5,14,50,233,1249,7595,49566),4):
    if n>4: P=grow(P)
    assert len(P)==cnt
    H=Counter()
    firstfail={}
    irr=0
    for j,F in enumerate(P,1):
        R=rotation(F)
        S=list(map(set,R))
        if any(len(S[v]&S[w])!=2 for v in range(n) for w in R[v] if v<w): continue
        irr+=1
        seen=set()
        jobs=[]
        for i,f in enumerate(F):
            k=key(R,face=f)
            if k not in seen:
                jobs.append(("patch",f,F[:i]+F[i+1:]))
                seen.add(k)
        seen=set()
        for a,q in enumerate(R):
            k=key(R,vertex=a)
            if k in seen: continue
            seen.add(k)
            B=tuple(w-(w>a) for w in q)
            T=tuple(tuple(w-(w>a) for w in f) for f in F if a not in f)
            jobs.append(("edge",B,T))
        for typ,B,T in jobs:
            k,fail=templates(B,T,typ=="patch")
            if fail is not None:
                H[typ,"failed"]+=1
                firstfail.setdefault(typ,(B,T,fail))
                continue
            b,m=len(B),len(T)
            H[typ,"passed"]+=1
            H[typ,"choices"]+=(1<<m) if typ=="patch" else (b+2)*(1<<(m+b-1))
            H[typ,"universal"]+=int(k==1)
            H[typ,"max"]=max(H[typ,"max"],k)
        if monotonic()-start>278: break
    print("sphere order",n,"parents",j,"of",cnt,"irreducibles",irr,
          "stats",dict(sorted(H.items())),"first failed stronger templates",firstfail,
          "elapsed",round(monotonic()-start,1),flush=True)
    if j<cnt or monotonic()-start>267: break
```
