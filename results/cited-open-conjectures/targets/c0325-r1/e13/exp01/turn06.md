```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from sympy import QQ, sqrt
from sympy.polys.rings import ring

def run(typ, coords, K):
    A,t = ring("t",K)
    P = [tuple(A.ground_new(K.convert(v)) for v in z) for z in coords]
    def dot(a,b): return sum((u*v for u,v in zip(a,b)),A.zero)
    def cross(a,b):
        return tuple(a[(k+1)%3]*b[(k+2)%3]-a[(k+2)%3]*b[(k+1)%3] for k in range(3))
    def project(q,L,c):
        a,b = dot(L,c),dot(L,q)
        assert a
        return tuple(a*u-b*v for u,v in zip(q,c))
    normals={}
    for a,b in combinations(range(9),2):
        N=cross(P[a],P[b])
        assert any(N)
        normals.setdefault(tuple(c for c in range(9) if not dot(N,P[c])),N)
    S=sorted(I for I in normals if 8 not in I)
    assert len(S)==11 and all(len(I)<=3 for I in S)
    L=[normals[I] for I in S]
    r=min(range(8),key=lambda c:-sum(c in I for I in S))
    through={k for k,I in enumerate(S) if r in I}
    @lru_cache(None)
    def monic(p): return p.monic() if p else p
    @lru_cache(None)
    def gcd(a,b): return monic(a.gcd(b))
    @lru_cache(None)
    def strip(a,b):
        if not b: return A.one
        while a!=A.one:
            d=gcd(a,b)
            if d==A.one: break
            a=a.exquo(d)
        return a
    def guard(k,z):
        return {monic(dot(N,z)) for I,N in normals.items() if I!=S[k]}-{A.one}
    stats=Counter()
    for i,j in combinations(sorted(set(range(11))-through),2):
        stats["seeds"]+=1
        a,b=S[i][:2]
        q=tuple(u+t*v for u,v in zip(P[a],P[b]))
        bj=project(q,L[j],P[r])
        bad0=guard(i,q)|guard(j,bj)
        if A.zero in bad0: continue
        @lru_cache(None)
        def pt(k,c): return project(q,L[k],P[c])
        @lru_cache(None)
        def rows(k):
            D=[]
            for c in range(9):
                if c in S[i] or c in S[k]: continue
                z=pt(k,c)
                bad=guard(k,z)
                if A.zero in bad: continue
                N=cross(bj,z)
                fs={monic(dot(N,P[d])) for d in range(9) if d not in S[j] and d not in S[k]}-{A.one}
                if A.zero in fs: fs={A.zero}
                if fs: D.append((c,bad,fs))
            return D
        @lru_cache(None)
        def joins(k,c,l,e):
            N=cross(pt(k,c),pt(l,e))
            return {monic(dot(N,P[d])) for d in range(9) if d not in S[k] and d not in S[l]}-{A.one}
        def choices(k,p):
            dom=set()
            for c,bad,fs in rows(k):
                w=p
                for b in bad:
                    w=strip(w,b)
                    if w==A.one: break
                if w!=A.one:
                    for f in fs:
                        u=gcd(w,f)
                        if u!=A.one: dom.add((c,u))
            return dom
        def extend(p,remaining,fixed):
            if not remaining:
                yield p,fixed
                return
            domains=[]
            for k in remaining:
                D=choices(k,p)
                for l,e in fixed:
                    nxt=set()
                    for c,w in D:
                        for f in joins(k,c,l,e):
                            u=gcd(w,f)
                            if u!=A.one: nxt.add((c,u))
                    D=nxt
                    if not D: break
                if not D: return
                domains.append((len(D),k,D))
            n,k,D=min(domains,key=lambda z:z[:2])
            for c,w in D:
                yield from extend(w,remaining-{k},fixed+((k,c),))
        allk=set(range(11))-{i,j}
        finite=[]
        for k in sorted(through):
            z=set().union(*(fs for c,bad,fs in rows(k)))
            if A.zero not in z: finite.append((len(z),k,z))
        if not finite:
            for k in allk-through:
                z=set().union(*(fs for c,bad,fs in rows(k)))
                if A.zero not in z: finite.append((len(z),k,z))
        if not finite:
            stats["unresolved curve seed"]+=1
            continue
        pool=set(min(finite,key=lambda z:z[:2])[2])
        for b in bad0:
            pool={strip(w,b) for w in pool}-{A.one}
        for k in sorted(through):
            pool={u for w in pool for c,u in choices(k,w)}
            if not pool: break
        if not pool: continue
        stats["uncoupled"]+=1
        partial=[(w,f) for p in pool for w,f in extend(p,through,())]
        if not partial: continue
        stats["coupled"]+=1
        for w,f in partial:
            for u,ass in extend(w,allk-through,f):
                stats["full branches"]+=1
                print("FULL",typ,i,j,str(u),ass,flush=True)
    print("type",typ,"witness red",r,"through",sorted(through),"seed counts",dict(stats),flush=True)

E=(1,0,0); F=(0,1,0); O=(0,0,1); U=(1,1,1)
fixed={
4:[E,F,(-2,-1,0),O,U,(-1,-1,1),(-1,0,1),(0,1,1),(-1,-1,0)],
5:[E,F,(-2,-1,0),O,U,(-1,0,1),(0,1,1),(2,1,2),(-1,-1,0)],
6:[E,F,(-2,-1,0),O,U,(-1,0,1),(0,1,1),(-2,-1,2),(-1,-1,0)],
7:[E,F,(1,1,0),O,(2,1,1),(1,0,1),(0,1,-2),U,(-2,-1,0)]}
for k,z in fixed.items(): run(k,z,QQ)
K=QQ.algebraic_field(sqrt(5))
x=K.from_sympy((1+sqrt(5))/2)
run(8,[E,F,(1,1,0),O,(x+1,x,x),(1,0,1),(0,1,-x),U,(-x-1,-x,0)],K)
```
