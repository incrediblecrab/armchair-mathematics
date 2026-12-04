```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time

# Audit the remaining four-vertex prerequisite by sharing information across
# one-vertex refinements. If an unnamed vertex of mask m wins at C, then it
# must still win at C when named. Conversely, in EVERY refinement the old
# cops can use all strategies already certified on the parent. Iterate both
# implications. No bound on the number of unnamed vertices is assumed.
E=tuple(combinations(range(4),2)); Q=tuple(range(4))
vac=[tuple(t for t in Q if t!=j) for j in Q]
def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x-=a
def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)
def seed(b,f):
    A=tuple(sum(1<<j for j in Q if i!=j and b>>E.index(tuple(sorted((i,j))))&1) for i in Q)
    for i in Q:A=add(A,(1<<i)|sum(1<<(4+j) for j in range(i) if f>>E.index((j,i))&1))
    return A
def rel(f,p):
    return sum(((f>>E.index(tuple(sorted((p[i],p[j])))))&1)<<t for t,(i,j) in enumerate(E))
def catalog(q):
    B={}
    for p in permutations(range(6)):
        if q==4 and abs(p[4]-p[5])!=1:continue
        k=sum(1<<t for t,(i,j) in enumerate(combinations(range(q),2)) if abs(p[i]-p[j])==1)
        ms=tuple(sum(1<<i for i in range(q) if abs(p[i]-p[j])==1) for j in range(q,6))
        B.setdefault(k,set()).add(ms)
    return B
cat={q:catalog(q) for q in (4,5)}
@lru_cache(None)
def subsets(n,q):
    return [(I,tuple(combinations(I,2))) for I in combinations(range(n),q)]
def patterns(A,q):
    for I,es in subsets(len(A),q):
        k=sum(((A[i]>>j)&1)<<t for t,(i,j) in enumerate(es))
        if k in cat[q]:yield I,cat[q][k]
@lru_cache(None)
def coord(n,j):
    h=1<<j
    return (((1<<(1<<n))-1)//((1<<h)+1))<<h
@lru_cache(maxsize=9000)
def cube(n,I,m):
    s=(1<<(1<<n))-1
    for t,i in enumerate(I):s &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return s
@lru_cache(None)
def configs(n):
    cs=list(combinations_with_replacement(range(n),3))
    return cs,{c:i for i,c in enumerate(cs)}

class Game:
    def __init__(self,A,R,F):
        self.A=A;self.n=n=len(A);self.named=(1<<n)-1
        ok=((1<<(1<<n))-1)&~cube(n,Q,0)
        for I,B in patterns(A,5):
            for m, in B:ok&=~cube(n,I,m)
        self.xs=xs=list(bits(ok))
        self.vid={m:n+i for i,m in enumerate(xs)}
        # Bit indices are dense, independent of the array of mask values.
        dense={m:1<<(n+i) for i,m in enumerate(xs)}
        def pack(s):return sum(dense[m] for m in bits(s))
        adj={m:ok for m in xs}
        for I,B in patterns(A,4):
            groups={}
            for x,y in B:groups[x]=groups.get(x,0)|cube(n,I,y)
            for x,bad in groups.items():
                if bad&ok:
                    for m in bits(cube(n,I,x)&ok):adj[m]&=~bad
        self.nb=nb=[a|(1<<i)|pack(ok&coord(n,i)) for i,a in enumerate(A)]
        nb.extend(m|dense[m]|pack(adj[m]) for m in xs)
        full=(1<<len(nb))-1
        self.cs,self.ix=configs(n)
        lists=[tuple(bits(a|(1<<i))) for i,a in enumerate(A)]
        self.mv=[tuple({self.ix[tuple(sorted(t))] for t in product(*(lists[i] for i in c))}) for c in self.cs]
        self.T=[full&~(nb[i]|nb[j]|nb[k]) for i,j,k in self.cs]
        self.fix={self.ix[c]:0 for c,r in R}
        for c,r in R:self.fix[self.ix[c]]|=1<<r
        self.vi=[self.ix[c] for c in vac]
        self.F=F
    def solve(self):
        T=self.T;fix=self.fix;A=self.A;nb=self.nb;vi=self.vi
        while True:
            if 0 in T or any(w&~T[d] for d,w in fix.items()):return False
            # Saturate mandatory named winners, including unique openings.
            new=False
            def force(d,s):
                nonlocal new
                if s<=self.named and s and not s&(s-1) and not fix.get(d,0)&s:
                    fix[d]=fix.get(d,0)|s;new=True
            for d,s in enumerate(T):force(d,s)
            for k,rs in list(fix.items()):
                for r in bits(rs):
                    for d in self.mv[k]:
                        opts=nb[r]&T[d]
                        if not opts:return False
                        force(d,opts)
            if new:continue
            for j in Q:
                other=[h for h in Q if h!=j]
                for tup in product(*(bits(fix.get(vi[h],0)) for h in other)):
                    idx=dict(zip(other,tup))
                    k0=sum(1<<t for t,(a,b) in enumerate(E) if j not in (a,b) and A[idx[a]]>>idx[b]&1)
                    for mask in range(8):
                        f=k0|sum(1<<E.index(tuple(sorted((j,h)))) for l,h in enumerate(other) if mask>>l&1)
                        if f not in self.F:
                            rm=T[vi[j]]
                            for l,r in enumerate(tup):rm&=nb[r] if mask>>l&1 else ~nb[r]
                            T[vi[j]]&=~rm
            if 0 in T or any(w&~T[d] for d,w in fix.items()):return False
            cache={}
            for s in set(T):
                z=0
                for r in bits(s):z|=nb[r]
                cache[s]=z
            reach=[cache[s] for s in T];change=False
            for k,(s,ds) in enumerate(zip(T,self.mv)):
                for d in ds:
                    s&=reach[d]
                    if not s:return False
                if s!=T[k]:T[k]=s;change=True
            if not change:return True

class Child:
    def __init__(self,P,m,R):
        self.m=m
        self.G=G=Game(add(P.A,m),R,P.F)
        self.old=[G.ix[c] for c in P.cs]
        n=P.n
        self.proj=list(range(n))+[P.vid[m]]+[P.vid[x&P.named] for x in G.xs]
        self.fib=[0]*len(P.nb)
        for j,i in enumerate(self.proj):self.fib[i]|=1<<j
    def solve(self,P):
        G=self.G
        cache={}
        for i,k in enumerate(self.old):
            s=P.T[i]
            if s not in cache:cache[s]=sum(self.fib[j] for j in bits(s))
            G.T[k]&=cache[s]
            if i in P.fix:G.fix[k]=G.fix.get(k,0)|P.fix[i]
        return G.solve()
    def projected(self):
        G=self.G
        cache={}
        for k in self.old:
            s=G.T[k]
            if s not in cache:
                z=0
                for j in bits(s):z|=1<<self.proj[j]
                cache[s]=z
            yield cache[s]

def coherent(A,R,F,end):
    P=Game(A,R,F)
    if not P.solve():return "closed parent",[]
    children={};dead=set();history=[]
    for m in P.xs:
        if time.monotonic()>end:return "time during child construction",history
        children[m]=Child(P,m,R)
    while True:
        if time.monotonic()>end:return "time",history
        old=tuple(P.T);oldfix=P.fix.copy()
        for m,H in list(children.items()):
            if not H.solve(P):
                dead.add(m);del children[m]
        for k in range(len(P.cs)):
            s=P.T[k]&P.named
            for m,H in children.items():
                if H.G.T[H.old[k]]>>P.n&1:s|=1<<P.vid[m]
            P.T[k]&=s
        if not P.solve():
            history.append((len(children),sum(x.bit_count() for x in P.T)))
            return "closed by naming",history
        # All actual winners coexist with at least one realization of each
        # disjunction whose alternatives are necessarily unnamed. The
        # projection of a child overestimates these coexisting winners.
        obligations=set()
        for s in P.T:
            if not s&P.named:obligations.add(s)
        for k,rs in P.fix.items():
            for r in bits(rs):
                for d in P.mv[k]:
                    s=P.nb[r]&P.T[d]
                    if not s&P.named:obligations.add(s)
        for s in sorted(obligations,key=int.bit_count)[:24]:
            supp=[children[P.xs[i-P.n]] for i in bits(s)]
            possible=[0]*len(P.cs)
            for H in supp:
                for k,v in enumerate(H.projected()):possible[k]|=v
            for k,v in enumerate(possible):P.T[k]&=v
        alive=P.solve()
        history.append((len(children),sum(x.bit_count() for x in P.T),len(obligations)))
        if not alive:return "closed by coexistence",history
        if tuple(P.T)==old and P.fix==oldfix:return "unresolved",history

start=time.monotonic()
for b,fs in [(7,[31]),(31,[31,63]),(63,[31,63])]:
    i=1 if b==7 else 0
    aut=[p for p in permutations(Q) if rel(b,p)==b]
    pool=set(fs)
    for f in fs:
        F={h for h in range(64) if all(
            not all(g>>E.index(tuple(sorted((i,j))))&1 for j in Q if i!=j)
            or min(rel(g,p) for p in aut if p[i]==i) in pool for g in (rel(h,p) for p in aut))}
        R=tuple((vac[j],4+j) for j in Q)
        result,hist=coherent(seed(b,f),R,F,min(start+250,time.monotonic()+47))
        if result.startswith("closed"):pool.remove(f)
        print("Q",b,"private mask",f,result,"(viable extensions, surviving parent states, joint obligations)",hist,flush=True)
    print("unresolved prerequisite masks",b,sorted(pool),flush=True)
```
