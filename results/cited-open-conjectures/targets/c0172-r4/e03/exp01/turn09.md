```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial
from time import monotonic
from pysat.solvers import Solver

start = monotonic()

# Independently certify completeness of the irreducible-atom generator.
# T[j] counts triangulated disks with ordered triangular boundary and j
# interior vertices (Tutte). If the outermost irreducible atom has i
# interior vertices, its 2i+1 inside faces independently receive disks.
@lru_cache(None)
def T(j):
    return 2*factorial(4*j+1)//(factorial(j+1)*factorial(3*j+2))

@lru_cache(None)
def coefficient(power,j):
    if power==0:
        return int(j==0)
    return sum(T(k)*coefficient(power-1,j-k) for k in range(j+1))

@lru_cache(None)
def atom(j):
    return T(j)-sum(atom(i)*coefficient(2*i+1,j-i) for i in range(1,j))

def rotations(F):
    s=[{} for _ in range(1+max(map(max,F)))]
    for a,b,c in F:
        s[a][b],s[b][c],s[c][a]=c,a,b
    R=[]
    for t in s:
        w=next(iter(t))
        q=[w]
        while t[q[-1]]!=w:
            q.append(t[q[-1]])
        assert len(q)==len(t)
        R.append(q)
    return R

def canonical(R,group=False):
    D=list(map(len,R))
    cnt=Counter(D)
    d=min(cnt,key=lambda k:(cnt[k],k))
    flags=[(D[w],D[q[(j+h)%d]],v,j,h)
           for v,q in enumerate(R) if len(q)==d for j,w in enumerate(q) for h in (-1,1)]
    pre=min(flags)[:2]
    best=None
    labs=[]
    for db,dc,v,j,h in flags:
        if (db,dc)!=pre: continue
        order,par,ids=[v],[R[v][j]],{v:0}
        code=bytearray()
        for i,a in enumerate(order):
            q=R[a]
            s=q.index(par[i])
            code.append(len(q))
            for z in range(len(q)):
                b=q[(s+h*z)%len(q)]
                if b not in ids:
                    ids[b]=len(order)
                    order.append(b)
                    par.append(a)
                code.append(ids[b])
        if best is None or code<best:
            best=code
            if group: labs=[order]
        elif group and code==best:
            labs.append(order)
    if not group: return bytes(best)
    inv=[labs[0].index(i) for i in range(len(R))]
    return [tuple(o[i] for i in inv) for o in labs]

def nextatoms(P):
    seen={}
    for F in P:
        R=rotations(F)
        n=len(R)
        for v,q in enumerate(R):
            d=len(q)
            for s in range(3,(d+2)//2+1):
                for i in range(d):
                    p=(q+q)[i:i+s]
                    if s==d+2-s and p[0]>p[-1]: continue
                    rm={frozenset((v,x,y)) for x,y in zip(p,p[1:])}
                    S=tuple(f for f in F if frozenset(f) not in rm)
                    S+=tuple((n,x,y) for x,y in zip(p,p[1:]))+((v,p[0],n),(v,n,p[-1]))
                    seen.setdefault(canonical(rotations(S)),S)
    return list(seen.values())

pairs=tuple(combinations(range(4),2))
def x(v,c): return 1+4*v+c

@lru_cache(maxsize=16384)
def palette(v):
    return [(x(v,0),x(v,1),x(v,2),x(v,3))]+[(-x(v,a),-x(v,b)) for a,b in pairs]

@lru_cache(maxsize=32768)
def rainbow(f):
    return [(-x(a,c),-x(b,c)) for a,b in combinations(f,2) for c in range(4)]

@lru_cache(maxsize=32768)
def dynamic(q):
    return [tuple(x(w,c) for c in range(4) if c not in S for w in q)
            for S in combinations(range(4),min(3,len(q))-1)]

def model(s,n):
    pos=set(s.get_model())
    return [next(c for c in range(4) if x(v,c) in pos) for v in range(n)]

def universal(N):
    n=len(N)
    q=N[0]
    a=q[0]
    b=next(w for w in q if w in N[a])
    cnf=[cl for v in range(n) for cl in palette(v)]
    cnf.extend((-x(v,c),-x(w,c)) for v,q in enumerate(N) for w in q if v<w for c in range(4))
    cnf.extend(cl for q in N for cl in dynamic(q))
    with Solver(name='g4',bootstrap_with=cnf) as s:
        if not s.solve(assumptions=[x(0,0),x(a,1),x(b,2)]): return False
        C=model(s,n)
        assert all(C[v]!=C[w] for v,q in enumerate(N) for w in q)
        assert all(len({C[w] for w in q})>=min(3,len(q)) for q in N)
        return True

def templates(B,F,N,patch):
    n,m,b=len(N),len(F),len(B)
    assert m==2*n-2-b
    E=[] if patch else list(zip(B,B[1:]+B[:1]))
    J=[]
    for v,w in E:
        j,=[i for i,f in enumerate(F) if v in f and w in f]
        J.append(j)
    L=m+len(E)
    triggers=[[1+i for i,f in enumerate(F) if v in f]+
              [1+m+j for j,e in enumerate(E) if v in e] for v in range(n)]
    U=list(range(L+1,L+1+n))
    R=list(range(4*n+1,4*n+1+m))
    G=list(range(4*n+m+1,4*n+m+1+n))
    icnf=[cl for v in range(n) for cl in palette(v)]
    icnf.extend((-r,)+cl for r,f in zip(R,F) for cl in rainbow(f))
    icnf.extend((-g,)+cl for g,q in zip(G,N) for cl in dynamic(q))
    ocnf=[(u,*t) for u,t in zip(U,triggers)]
    ocnf.extend((-u,-i) for u,t in zip(U,triggers) for i in t)
    pins0=[x(v,c) for c,v in enumerate(B)] if patch else [x(0,0)]
    total=0
    with Solver(name='g4',bootstrap_with=icnf) as inner:
        for root in range(-1,len(E)):
            exc=set() if root<0 else set(E[root])
            need=[v for v in range(n) if v not in exc]
            pins=pins0
            if root>=0:
                a,b0=E[root]
                z,=set(F[J[root]])-exc
                pins=[x(a,0),x(b0,1),x(z,2)]
            with Solver(name='g4',bootstrap_with=ocnf) as outer:
                if root>=0: outer.add_clause([-(m+1+root)])
                while outer.solve():
                    O=set(outer.get_model())
                    M=[i for i in range(m) if 1+i in O]
                    A=[j for j in range(len(E)) if 1+m+j in O]
                    touched={v for i in M for v in F[i]}|{v for j in A for v in E[j]}
                    untouched=[v for v in need if U[v] in O]
                    assert set(untouched)==set(need)-touched
                    req=set(M)|{J[j] for j in A}
                    sr,sg=[R[i] for i in sorted(req)],[G[v] for v in untouched]
                    if not any(inner.solve(assumptions=pins+t) for t in
                               (R+sg,sr+[G[v] for v in need],sr+sg)):
                        return total,(root,M,A)
                    C=model(inner,n)
                    if root>=0: assert (C[a],C[b0],C[z])==(0,1,2)
                    if patch: assert [C[v] for v in B]==[0,1,2]
                    bad={i for i,f in enumerate(F) if len({C[w] for w in f})<3}
                    vbad=[v for v in need if len({C[w] for w in N[v]})<min(3,len(N[v]))]
                    assert not (bad&req) and not (set(vbad)&set(untouched))
                    block=[1+i for i in bad]+[1+m+j for j in range(len(E)) if J[j] in bad]
                    block += [U[v] for v in vbad]
                    assert not O.intersection(block)
                    outer.add_clause(block)
                    total+=1
    return total,None

P=[tuple((0,2+i,2+(i+1)%4) for i in range(4))+
   tuple((1,2+(i+1)%4,2+i) for i in range(4))]
for n in range(6,16):
    if n>6: P=nextatoms(P)
    mass=0
    H=Counter()
    fail={}
    for j,F in enumerate(P,1):
        R=rotations(F)
        Q=list(map(set,R))
        assert all(len(Q[v]&Q[w])==2 for v in range(n) for w in Q[v] if v<w)
        aut=canonical(R,True)
        flags=12*(n-2)
        assert flags%len(aut)==0
        mass+=flags//len(aut)
        if n<14: continue
        N=[tuple(sorted(q)) for q in R]
        univ=universal(N)
        jobs=[]
        seen=set()
        for i,f in enumerate(F):
            if tuple(sorted(f)) in seen: continue
            seen.update(tuple(sorted(g[v] for v in f)) for g in aut)
            jobs.append(('patch',f,F[:i]+F[i+1:],N,univ))
        seen=set()
        for a,q in enumerate(R):
            if a in seen: continue
            seen.update(g[a] for g in aut)
            B=tuple(v-(v>a) for v in q)
            D=[tuple(w-(w>a) for w in N[v] if w!=a) for v in range(n) if v!=a]
            F0=tuple(tuple(v-(v>a) for v in f) for f in F if a not in f)
            jobs.append(('edge',B,F0,D,universal(D)))
        for typ,B,F0,D,u in jobs:
            k,why=(1,None) if u else templates(B,F0,D,typ=='patch')
            if why is not None:
                H[typ,'failed']+=1
                fail.setdefault(typ,(B,F0,why))
                continue
            H[typ,'passed']+=1
            H[typ,'universal']+=u
            H[typ,'choices']+=(1<<len(F0)) if typ=='patch' else (len(B)+2)*(1<<(len(F0)+len(B)-1))
            H[typ,'max']=max(H[typ,'max'],k)
        if j%2000==0:
            print("progress",n,j,len(P),"elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>279: break
    if j==len(P):
        assert mass==atom(n-3),(n,mass,atom(n-3))
    print("order",n,"irreducibles",len(P),"processed",j,"rooted mass",mass,
          "Tutte target",atom(n-3),"stats",dict(sorted(H.items())),"template failures",fail,
          "elapsed",round(monotonic()-start,1),flush=True)
    if j<len(P) or monotonic()-start>270: break
```
