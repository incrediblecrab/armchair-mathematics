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
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def project(q,L,c):
    return tuple(dot(L,c)*u-dot(L,q)*v for u,v in zip(q,c))
@lru_cache(None)
def fac(f):
    return frozenset(z for z,e in f.factor_list()[1])
def univ(f):
    return R.from_dict({(m[-1],):QQ(v) for m,v in f.items()}).monic()
@lru_cache(None)
def res(f,g):
    v=f.resultant(g)
    assert v
    return frozenset(univ(z) for z,e in v.factor_list()[1])
@lru_cache(None)
def real(h):
    return Poly(h.as_expr()).count_roots(-oo,oo)>0
@lru_cache(None)
def coeffs(f):
    if not f: return ()
    out=[{} for _ in range(f.degree(0)+1)]
    for (i,j),v in f.items(): out[i][(j,)]=QQ(v)
    return tuple(R.from_dict(d) for d in out)

# Arithmetic in (Q[x]/h)[t]. A tuple is in increasing t-degree.
# The zero tuple is the unrestricted equation, not an empty root set.
def fiber(h):
    one=(R.one,)
    @lru_cache(None)
    def inv(a): return a.gcdex(h)[0].rem(h)
    def trim(p):
        p=list(p)
        while p and not p[-1]: p.pop()
        return tuple(p)
    def monic(p):
        p=trim(p)
        if not p or p[-1]==R.one: return p
        d=inv(p[-1])
        return tuple((v*d).rem(h) for v in p)
    @lru_cache(None)
    def at(f): return monic(tuple(v.rem(h) for v in coeffs(f)))
    def divmod1(p,q):
        assert q and q[-1]==R.one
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
        while q: p,q=q,monic(divmod1(p,q)[1])
        return p
    @lru_cache(None)
    def strip(p,q):
        if not q: return one
        while p!=one:
            g=gcd(p,q)
            if g==one: break
            p,rem=divmod1(p,g)
            assert not rem
        return p
    return at,gcd,strip,one

families={
1: ([(1,0,0),(0,1,0),(-1,1,0),(1,x,0),(0,0,1),(1,1,1),(1,0,1),(0,1,1),(-1,-1,0)],
    [x,x+1,x-1]),
2: ([(1,0,0),(0,1,0),(1,x,0),(1-x,x,0),(0,0,1),(1,1,1),(x-1,0,x),(0,1,1),(-1,-1,0)],
    [x,2*x-1,x-1]),
15: ([(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,0,x),(-1,-x,x*x-x),(1,x,x),(0,-1,x-0+2*x-1),(-1,-1,0)],
     [x,x-1,x*x-x+1])}
# Type 15's last finite blue-support construction uses red 7=(0,-1,x-1).
families[15][0][7]=(0,-1,x-1)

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
    def guards(k,q):
        gs=set()
        for I,N in normals.items():
            if I==S[k]: continue
            v=dot(N,q)
            if not v: return None
            gs.update(fac(v))
        return frozenset(gs)
    totals=Counter(); survivor_seeds=[]; examples=[]
    for i,j in combinations([k for k,I in enumerate(S) if r not in I],2):
        a,b=S[i][:2]
        q=tuple(u+t*v for u,v in zip(P[a],P[b]))
        bj=project(q,L[j],P[r])
        gi,gj=guards(i,q),guards(j,bj)
        if gi is None or gj is None: continue
        bad0=gi|gj
        rows={}; clauses=[]
        for k in through:
            row=[]; allf=set()
            for c in range(9):
                if c in S[i] or c in S[k]: continue
                bk=project(q,L[k],P[c]); bad=guards(k,bk)
                if bad is None: continue
                opts=set()
                for d in range(9):
                    if d in S[j] or d in S[k] or d==c: continue
                    F=dot(cross(bj,bk),P[d])
                    if not F:
                        opts={A.zero}; break
                    opts.update(fac(F)-bad-bad0)
                if opts:
                    row.append((c,bad,opts)); allf.update(opts)
            rows[k]=row
            if A.zero not in allf: clauses.append(allf)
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
        hs={h for h in hs-excluded if real(h)}
        totals["seed/minpoly pairs"]+=len(hs)
        alive=[]
        for h in sorted(hs,key=str):
            at,gcd,strip,one=fiber(h)
            Gb={at(g) for g in bad0}
            if () in Gb: continue
            branches={}
            for k,raw in rows.items():
                B=[]
                for c,bad,opts in raw:
                    guards1={at(g) for g in bad}-{one}
                    opts1={at(f) for f in opts}-{one}
                    if () not in guards1 and opts1:
                        B.append((c,guards1,opts1))
                branches[k]=B
            finite=[]
            for k,B in branches.items():
                opts=set().union(*(z for c,g,z in B))
                if () not in opts: finite.append((len(opts),k,opts))
            if not finite:
                totals["unrestricted fiber not resolved"]+=1
                alive.append(str(h)); continue
            pool=min(finite,key=lambda z:z[:2])[2]
            for g in Gb-{one}: pool={strip(p,g) for p in pool}-{one}
            for k in sorted(branches,key=lambda k:len(branches[k])):
                new=set()
                for p in pool:
                    for c,guards1,opts in branches[k]:
                        v=p
                        for g in guards1:
                            v=strip(v,g)
                            if v==one: break
                        if v!=one: new.update(gcd(v,z) for z in opts)
                pool=new-{one}
                if not pool: break
            if pool:
                totals["compatible seed/minpoly pairs"]+=1
                alive.append(str(h))
                if len(examples)<4:
                    examples.append((i,j,str(h),[tuple(map(str,p)) for p in sorted(pool,key=str)]))
        if alive: survivor_seeds.append((i,j,alive))
    print("TYPE",typ,"red witness",r,"four-support exact fiber results",dict(totals),
          "surviving seeds",len(survivor_seeds),flush=True)
    print("seed exceptions",survivor_seeds,"examples",examples,flush=True)
    fac.cache_clear(); res.cache_clear(); coeffs.cache_clear()
```
