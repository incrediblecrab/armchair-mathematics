```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from sympy import ZZ, QQ, Poly, oo
from sympy.polys.rings import ring

A,t,x=ring("t,x",ZZ)
R,X=ring("x",QQ)
def dot(a,b): return sum(u*v for u,v in zip(a,b))
def cross(a,b):
    return tuple(a[(k+1)%3]*b[(k+2)%3]-a[(k+2)%3]*b[(k+1)%3] for k in range(3))
def project(q,L,c):
    a,b=dot(L,c),dot(L,q)
    return tuple(a*u-b*v for u,v in zip(q,c))
@lru_cache(None)
def fac(f): return frozenset(z for z,e in f.factor_list()[1])
def univ(f): return R.from_dict({(m[-1],):QQ(v) for m,v in f.items()}).monic()
@lru_cache(None)
def res(f,g):
    z=f.resultant(g)
    assert z
    return {univ(h) for h,e in z.factor_list()[1]}
@lru_cache(None)
def real(h): return Poly(h.as_expr()).count_roots(-oo,oo)>0
@lru_cache(None)
def coeffs(f):
    if not f: return ()
    out=[{} for _ in range(f.degree(0)+1)]
    for (i,j),v in f.items(): out[i][(j,)]=QQ(v)
    return tuple(R.from_dict(d) for d in out)

def fiber(h):
    one=(R.one,)
    @lru_cache(None)
    def inv(a): return a.gcdex(h)[0].rem(h)
    def monic(p):
        p=list(p)
        while p and not p[-1]: p.pop()
        if not p or p[-1]==R.one: return tuple(p)
        b=inv(p[-1])
        return tuple((u*b).rem(h) for u in p)
    @lru_cache(None)
    def at(f): return monic(v.rem(h) for v in coeffs(f))
    def divide(p,q):
        p=list(p); z=[R.zero]*max(0,len(p)-len(q)+1)
        while len(p)>=len(q):
            a=p[-1]; k=len(p)-len(q); z[k]=a
            for i,b in enumerate(q): p[k+i]-=(a*b).rem(h)
            while p and not p[-1]: p.pop()
        return tuple(z),tuple(p)
    @lru_cache(None)
    def gcd(p,q):
        if p==q: return p
        if p==one or q==one: return one
        while q: p,q=q,monic(divide(p,q)[1])
        return p
    @lru_cache(None)
    def strip(p,q):
        if not q: return one
        while p!=one:
            g=gcd(p,q)
            if g==one: break
            p,rem=divide(p,g)
            assert not rem
        return p
    return at,gcd,strip,one

families={
1: ([(1,0,0),(0,1,0),(-1,1,0),(1,x,0),(0,0,1),(1,1,1),(1,0,1),(0,1,1),(-1,-1,0)], [x,x+1,x-1]),
2: ([(1,0,0),(0,1,0),(1,x,0),(1-x,x,0),(0,0,1),(1,1,1),(x-1,0,x),(0,1,1),(-1,-1,0)], [x,2*x-1,x-1]),
15: ([(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,0,x),(-1,-x,x*x-x),(1,x,x),(0,-1,x-1),(-1,-1,0)], [x,x-1,x*x-x+1])}

for typ,(coords,exc) in families.items():
    P=[tuple(A(v) for v in z) for z in coords]
    excluded={univ(f) for f in exc}
    normals={}
    for a,b in combinations(range(9),2):
        N=cross(P[a],P[b])
        normals.setdefault(tuple(c for c in range(9) if not dot(N,P[c])),N)
    S=sorted(I for I in normals if 8 not in I)
    L=[normals[I] for I in S]
    assert len(S)==11
    r=min(range(8),key=lambda c:-sum(c in I for I in S))
    through=[k for k,I in enumerate(S) if r in I]
    def guard(k,q):
        out=set()
        for I,N in normals.items():
            if I==S[k]: continue
            v=dot(N,q)
            if not v: return None
            out.update(fac(v))
        return frozenset(out)
    stats=Counter(); survivors=[]
    for i,j in combinations([k for k,I in enumerate(S) if r not in I],2):
        a,b=S[i][:2]
        q=tuple(u+t*v for u,v in zip(P[a],P[b]))
        bj=project(q,L[j],P[r])
        gi,gj=guard(i,q),guard(j,bj)
        if gi is None or gj is None: continue
        bad0=gi|gj
        @lru_cache(None)
        def pt(k,c): return project(q,L[k],P[c])
        @lru_cache(None)
        def joins(k,c,l,e):
            N=cross(pt(k,c),pt(l,e))
            return tuple(dot(N,P[d]) for d in range(9) if d not in S[k] and d not in S[l])
        @lru_cache(None)
        def rows(k):
            B=[]
            for c in range(9):
                if c in S[i] or c in S[k]: continue
                z=pt(k,c); bad=guard(k,z)
                if bad is None: continue
                N=cross(bj,z)
                opts=set()
                for d in range(9):
                    if d in S[j] or d in S[k]: continue
                    F=dot(N,P[d])
                    if not F: opts={A.zero}; break
                    opts.update(fac(F)-bad-bad0)
                if opts: B.append((c,bad,opts))
            return B
        clauses=[]
        for k in through:
            atoms=set().union(*(o for c,b,o in rows(k)))
            if A.zero not in atoms: clauses.append(atoms)
        clauses.sort(key=len)
        assert clauses
        hs=set()
        for f in clauses[0]:
            if f.degree(0)==0: hs.add(univ(f)); continue
            H=None
            for other in clauses[1:]:
                if f in other: continue
                Z=set().union(*(res(f,g) for g in other))-excluded
                H=Z if H is None else H&Z
                if not H: break
            assert H is not None, ("curve",typ,i,j,f)
            hs.update(H)
        for h in sorted((h for h in hs-excluded if real(h)),key=str):
            stats["resultant"]+=1
            at,gcd,strip,one=fiber(h)
            G={at(g) for g in bad0}
            if () in G: continue
            @lru_cache(None)
            def choices(k):
                out=[]
                for c,b,o in rows(k):
                    guards={at(g) for g in b}-{one}
                    opts={at(f) for f in o}-{one}
                    if () not in guards and opts: out.append((c,guards,opts))
                return out
            finite=[]
            for k in through:
                z=set().union(*(o for c,b,o in choices(k)))
                if () not in z: finite.append((len(z),k,z))
            assert finite
            pool=set(min(finite,key=lambda z:z[:2])[2])
            for g in G-{one}: pool={strip(p,g) for p in pool}-{one}
            def options(k,p):
                ans=set()
                for c,guards,opts in choices(k):
                    u=p
                    for g in guards:
                        u=strip(u,g)
                        if u==one: break
                    if u!=one:
                        for f in opts:
                            v=gcd(u,f)
                            if v!=one: ans.add((c,v))
                return ans
            for k in through:
                pool={v for p in pool for c,v in options(k,p)}
                if not pool: break
            if not pool: continue
            stats["four uncoupled"]+=1
            def extend(p,remaining,fixed):
                if not remaining:
                    yield p,fixed
                    return
                domains=[]
                for k in remaining:
                    D=options(k,p)
                    for l,e in fixed:
                        new=set()
                        for c,v in D:
                            for F in joins(k,c,l,e):
                                w=gcd(v,at(F))
                                if w!=one: new.add((c,w))
                        D=new
                        if not D: break
                    if not D: return
                    domains.append((len(D),k,D))
                _,k,D=min(domains,key=lambda z:z[:2])
                for c,v in D:
                    yield from extend(v,remaining-{k},fixed+((k,c),))
            coupled=[(v,f) for p in pool for v,f in extend(p,set(through),())]
            if not coupled: continue
            stats["four coupled"]+=1
            rest=set(range(11))-{i,j}-set(through)
            full=[(w,g) for v,f in coupled for w,g in extend(v,rest,f)]
            if full:
                stats["all ten joins coupled"]+=1
                survivors.append((i,j,str(h),[(tuple(map(str,w)),g) for w,g in full]))
        rows.cache_clear(); joins.cache_clear(); pt.cache_clear()
    print("TYPE",typ,"witness",r,"seed/minpoly counts",dict(stats),
          "full survivors",survivors,flush=True)
    fac.cache_clear(); res.cache_clear(); coeffs.cache_clear()
```
