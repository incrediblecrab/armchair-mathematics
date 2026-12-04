```python
import os, tempfile, json, sys
from pathlib import Path

source = r'''
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter

E4 = tuple(combinations(range(4),2))
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def graph(n,e):
    a=[0]*n
    for u,v in e:
        a[u]|=1<<v
        a[v]|=1<<u
    return tuple(a)
def private(b,f):
    return graph(9,[e for j,e in enumerate(E4) if not b>>j&1]
                 +[(u,4) for u in range(4)]+[(u,u+5) for u in range(4)]
                 +[(u+5,v+5) for j,(u,v) in enumerate(E4) if f>>j&1])
def add(a,m):
    n=len(a)
    return tuple(x|(((m>>i)&1)<<n) for i,x in enumerate(a))+(m,)
def path6(a):
    def go(p,avail):
        if len(p)==6: return p
        i=p[-1]
        for j in bits(a[i]&avail):
            w=go(p+(j,),avail&~(a[i]|(1<<i)))
            if w: return w
    for i in range(len(a)):
        w=go((i,),((1<<len(a))-1)^(1<<i))
        if w: return w
    return None

def catalog(q):
    d={}
    for p in permutations(range(6)):
        if q==4 and abs(p[4]-p[5])!=1: continue
        key=sum(1<<j for j,(u,v) in enumerate(combinations(range(q),2)) if abs(p[u]-p[v])==1)
        masks=tuple(sum(1<<u for u in range(q) if abs(p[u]-p[t])==1) for t in range(q,6))
        d.setdefault(key,set()).add(masks)
    return d
bad5,bad4=catalog(5),catalog(4)
@lru_cache(maxsize=24)
def combs(n,q):
    return [(I,tuple(combinations(I,2))) for I in combinations(range(n),q)]
def patterns(a,q,cat):
    for I,E in combs(len(a),q):
        k=sum(((a[u]>>v)&1)<<j for j,(u,v) in enumerate(E))
        if k in cat: yield I,cat[k]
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
def extensions(a):
    n=len(a)
    ok=((1<<(1<<n))-1) & ~cube(n,(0,1,2,3,4),0)
    for I,B in patterns(a,5,bad5):
        for m, in B:
            ok &= ~cube(n,I,m)
    return ok
def proj(m,I):
    return sum(((m>>i)&1)<<t for t,i in enumerate(I))
def pmask(a):
    return sum(((a[u+5]>>(v+5))&1)<<j for j,(u,v) in enumerate(E4))
def private_index(m):
    t=m&31
    return t.bit_length()-1 if t in (1,2,4,8) else -1

class Model:
    # Vertices 0..n-1 are named. Each other index represents every
    # unnamed vertex with that mask; these are possible, not asserted.
    def __init__(self,a,maximum=False):
        self.a=a
        self.n=n=len(a)
        xs=list(bits(extensions(a)))
        def gain(m,i):
            return sum(((m>>(5+j))&1)-((a[5+i]>>(5+j))&1) for j in range(4) if j!=i)
        if maximum:
            xs=[m for m in xs if private_index(m)<0 or gain(m,private_index(m))<=0]
        self.xs=xs
        nb=[x|(1<<i) for i,x in enumerate(a)]
        allx=((1<<len(xs))-1)<<n
        typ=[m|allx for m in xs]
        for k,m in enumerate(xs,n):
            for i in bits(m): nb[i]|=1<<k
        for I,B in patterns(a,4,bad4):
            groups=[0]*16
            for k,m in enumerate(xs):
                groups[proj(m,I)]|=1<<(k+n)
            for x,y in B:
                if not groups[y]: continue
                for k in bits(groups[x]>>n): typ[k]&=~groups[y]
        if maximum:
            priv=[(k,m,private_index(m)) for k,m in enumerate(xs) if private_index(m)>=0]
            for k,m,i in priv:
                for l,v,j in priv:
                    if i==j: continue
                    delta=1-((a[5+i]>>(5+j))&1)
                    for h in range(4):
                        if h not in (i,j):
                            delta+=((m>>(5+h))&1)-((a[5+i]>>(5+h))&1)
                            delta+=((v>>(5+h))&1)-((a[5+j]>>(5+h))&1)
                    if delta>0: typ[k]&=~(1<<(n+l))
        self.nb=tuple(nb+[x|(1<<(k+n)) for k,x in enumerate(typ)])
        self.full=(1<<len(self.nb))-1
        self.cs=cs=list(combinations_with_replacement(range(n),3))
        self.ci=ci={c:k for k,c in enumerate(cs)}
        moves=[tuple(bits(x|(1<<i))) for i,x in enumerate(a)]
        self.moves=[tuple(sorted({ci[tuple(sorted(t))] for t in product(*(moves[i] for i in c))})) for c in cs]
        self.t0=[self.full&~(nb[i]|nb[j]|nb[k]) for i,j,k in cs]
    def reach(self,S):
        out=0
        for i in bits(S): out |= self.nb[i]
        return out
    def step(self,T):
        cache={0:0}
        for s in set(T):
            if s: cache[s]=self.reach(s)
        reach=[cache[s] for s in T]
        out=[]
        for s,mv in zip(T,self.moves):
            for d in mv:
                s &= reach[d]
                if not s: break
            out.append(s)
        return out
    def solve(self,limit=40):
        T=self.t0
        hist=[]
        for t in range(limit+1):
            hist.append((sum(x.bit_count() for x in T),T.count(0)))
            if 0 in T or t==limit: break
            U=self.step(T)
            if U==T: break
            T=U
        return T,hist
'''
fd, fname = tempfile.mkstemp(prefix="bicq_model_",suffix=".py")
with os.fdopen(fd,"w") as out: out.write(source)
exec(compile(source,fname,"exec"))
data=json.loads(Path("/tmp/rooted_biclique_wz2u8czg.json").read_text())
print("helper:",fname)
print("b f | unrestricted types, history (safe states,empty openings) | maximum-private-edge types, history")
for b,f in data["private"]:
    a=private(b,f)
    assert not path6(a)
    M=Model(a)
    # Independent check of all type edges at these small seeds by
    # testing every extension of a named first type.
    for k,m in enumerate(M.xs):
        ok=extensions(add(a,m))
        expected=sum(1<<(9+l) for l,y in enumerate(M.xs) if (ok>>(y|512))&1)
        assert expected==M.nb[9+k]&~511
    _,h=M.solve()
    N=Model(a,True)
    _,g=N.solve()
    print(b,f,"|",len(M.xs),h,"|",len(N.xs),g,flush=True)
```
