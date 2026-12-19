```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

E = tuple(combinations(range(4),2))
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def graph(n,edges):
    A=[0]*n
    for u,v in edges:
        A[u]|=1<<v
        A[v]|=1<<u
    return tuple(A)
def seed(b,f):
    return graph(9,[e for j,e in enumerate(E) if not b>>j&1]+[(i,4) for i in range(4)]
                 +[(i,i+5) for i in range(4)]+[(u+5,v+5) for j,(u,v) in enumerate(E) if f>>j&1])
def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)
def p6(A):
    def go(v,allowed,left):
        if left==1: return bool(A[v]&allowed)
        rest=allowed&~(A[v]|(1<<v))
        return any(go(w,rest,left-1) for w in bits(A[v]&allowed))
    return any(go(v,((1<<len(A))-1)^(1<<v),5) for v in range(len(A)))
def relabel(f,p):
    return sum(((f>>E.index(tuple(sorted((p[u],p[v])))))&1)<<j for j,(u,v) in enumerate(E))
def catalog(q):
    d={}
    for p in permutations(range(6)):
        if q==4 and abs(p[4]-p[5])!=1: continue
        key=sum(1<<j for j,(u,v) in enumerate(combinations(range(q),2)) if abs(p[u]-p[v])==1)
        vals=tuple(sum(1<<u for u in range(q) if abs(p[u]-p[t])==1) for t in range(q,6))
        d.setdefault(key,set()).add(vals)
    return d
cats={q:catalog(q) for q in (4,5)}
@lru_cache(None)
def combs(n,q):
    return [(I,tuple(combinations(I,2))) for I in combinations(range(n),q)]
def patterns(A,q):
    for I,es in combs(len(A),q):
        k=sum(((A[u]>>v)&1)<<j for j,(u,v) in enumerate(es))
        if k in cats[q]: yield I,cats[q][k]
@lru_cache(None)
def coord(n,j):
    h=1<<j
    return (((1<<(1<<n))-1)//((1<<h)+1))<<h
@lru_cache(maxsize=24000)
def cube(n,I,m):
    x=(1<<(1<<n))-1
    for t,i in enumerate(I):
        x &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return x
def extensions(A):
    n=len(A)
    ok=((1<<(1<<n))-1)&~cube(n,(0,1,2,3,4),0)
    for I,B in patterns(A,5):
        for m, in B: ok &= ~cube(n,I,m)
    return ok
def proj(m,I):
    return sum(((m>>i)&1)<<t for t,i in enumerate(I))
def priv(m):
    q=m&31
    return q.bit_length()-1 if q in (1,2,4,8) else -1

class Model:
    def __init__(self,A,maximum):
        self.n=n=len(A)
        xs=list(bits(extensions(A)))
        def gain(m,i):
            return sum(((m>>(5+j))&1)-((A[5+i]>>(5+j))&1) for j in range(4) if j!=i)
        def pair(m,i,v,j,edge):
            return (gain(m,i)+gain(v,j)+edge-((m>>(5+j))&1)
                    -((v>>(5+i))&1)+((A[5+i]>>(5+j))&1))
        if maximum:
            xs=[m for m in xs if priv(m)<0 or
                (gain(m,priv(m))<=0 and all(priv(A[h]) in (-1,priv(m)) or
                pair(m,priv(m),A[h],priv(A[h]),(m>>h)&1)<=0 for h in range(9,n)))]
        self.xs=xs
        nb=[a|(1<<i) for i,a in enumerate(A)]
        allx=((1<<len(xs))-1)<<n
        typ=[m|allx for m in xs]
        for k,m in enumerate(xs,n):
            for i in bits(m): nb[i]|=1<<k
        for I,B in patterns(A,4):
            groups=[0]*16
            for k,m in enumerate(xs):
                groups[proj(m,I)]|=1<<(k+n)
            for x,y in B:
                if groups[y]:
                    for k in bits(groups[x]>>n): typ[k]&=~groups[y]
        if maximum:
            ps=[(k,m,priv(m)) for k,m in enumerate(xs) if priv(m)>=0]
            for k,m,i in ps:
                for l,v,j in ps:
                    if i!=j and pair(m,i,v,j,1)>0: typ[k]&=~(1<<(n+l))
        self.nb=tuple(nb+[x|(1<<(k+n)) for k,x in enumerate(typ)])
        self.cs=cs=list(combinations_with_replacement(range(n),3))
        self.ci=ci={c:k for k,c in enumerate(cs)}
        moves=[tuple(bits(a|(1<<i))) for i,a in enumerate(A)]
        self.moves=[tuple(sorted({ci[tuple(sorted(t))] for t in product(*(moves[i] for i in c))})) for c in cs]
        full=(1<<len(self.nb))-1
        self.t0=[full&~(nb[i]|nb[j]|nb[k]) for i,j,k in cs]
    def solve(self,required=()):
        T=self.t0
        hist=[]
        while True:
            hist.append((sum(x.bit_count() for x in T),T.count(0)))
            if 0 in T or any(not T[self.ci[c]]>>r&1 for c,r in required):
                return False,T,hist
            cache={}
            for s in set(T):
                z=0
                for i in bits(s): z|=self.nb[i]
                cache[s]=z
            reach=[cache[s] for s in T]
            U=[]
            for s,mv in zip(T,self.moves):
                for d in mv:
                    s&=reach[d]
                    if not s: break
                U.append(s)
            if U==T: return True,T,hist
            T=U
    def branch(self,T,req):
        named=(1<<self.n)-1
        opt=[(s.bit_count(),c,s,"opening") for c,s in zip(self.cs,T) if not s&named]
        for c,r in req:
            for d in self.moves[self.ci[c]]:
                s=self.nb[r]&T[d]
                if not s&named: opt.append((s.bit_count(),self.cs[d],s,"reply"))
        if not opt: return None
        _,c,s,why=min(opt)
        return c,[self.xs[i-self.n] for i in bits(s)],why

cases=[]
for b in (7,13,15,30,31,63):
    aut=[p for p in permutations(range(4)) if p[0]==0 and relabel(b,p)==b]
    for f in range(64):
        if f==min(relabel(f,p) for p in aut) and not p6(seed(b,f)): cases.append((b,f))
print("rooted private cases",cases,flush=True)
assert len(cases)==11
live=[]
for b,f in cases:
    A=seed(b,f)
    M=Model(A,False)
    assert M.xs==[m for m in range(512) if m&31 and not p6(add(A,m))]
    for k,m in enumerate(M.xs):
        ok=extensions(add(A,m))
        expect=sum(1<<(9+l) for l,y in enumerate(M.xs) if (ok>>(y|512))&1)
        assert expect==(M.nb[9+k]&~511)
    _,_,h=M.solve()
    N=Model(A,True)
    alive,T,g=N.solve()
    br=N.branch(T,()) if alive else None
    if alive: live.append((b,f,br))
    print("b,f",b,f,"raw",len(M.xs),h,"max",len(N.xs),g,"split",br,flush=True)

# One level of simultaneous obligations: the robber named for the chosen
# opening must still win there after its whole neighborhood has been fixed.
start=time.monotonic()
for b,f,br in live:
    if br is None: continue
    c,masks,_=br
    A=seed(b,f)
    out=[]
    for m in masks:
        if time.monotonic()-start>150: break
        N=Model(add(A,m),True)
        req=[(c,9)]
        alive,T,h=N.solve(req)
        q=N.branch(T,req) if alive else None
        out.append((m,"alive" if alive else "closed",len(h)-1,
                    None if q is None else (q[0],len(q[1]),q[2])))
    print("refine",b,f,"processed",len(out),"of",len(masks),out,flush=True)
```
