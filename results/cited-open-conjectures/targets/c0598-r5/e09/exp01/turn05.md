```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from functools import reduce, lru_cache
from operator import and_
from collections import Counter
from pysat.solvers import Solver
import time, zlib, base64

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def graph(n,E):
    g=[0]*n
    for i,j in E:
        g[i]|=1<<j
        g[j]|=1<<i
    return tuple(g)
def add(g,m):
    return tuple(a|((m>>i&1)<<len(g)) for i,a in enumerate(g))+(m,)
def code(g,S):
    return sum((g[i]>>j&1)<<k for k,(i,j) in enumerate(cc(S,2)))
P=set()
B5=[set() for _ in range(1024)]
B4=[set() for _ in range(64)]
for p in permutations(range(6)):
    if p[0]<p[-1]:
        g=graph(6,zip(p,p[1:]))
        P.add(code(g,range(6)))
        B5[code(g,range(5))].add(g[5]&31)
        if g[4]&32:
            B4[code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(P)==360
@lru_cache(None)
def planes(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
def groups(p,S,f):
    z=[f]
    for v in S:
        z=[a&~p[v] for a in z]+[a&p[v] for a in z]
    return z

class Bag:
    def __init__(self,g,req):
        n=self.n=len(g)
        p=planes(n)
        ok=p[0]|p[1]|p[2]|p[3]
        f=(1<<(1<<n))-1
        for S in cc(range(n),5):
            d=B5[code(g,S)]
            if d:
                z=groups(p,S,f)
                for i in d: ok&=~z[i]
        self.m=list(bits(ok))
        out=((1<<len(self.m))-1)<<n
        self.full=out|((1<<n)-1)
        con=[sum(1<<(n+j) for j,m in enumerate(self.m) if m>>v&1) for v in range(n)]
        nb=self.nb=[g[i]|(1<<i)|con[i] for i in range(n)]+[m|out for m in self.m]
        for S in cc(range(n),4):
            d=B4[code(g,S)]
            if d:
                z=groups(con,S,out)
                cut=[0]*16
                for i,j in d: cut[i]|=z[j]
                for i,b in enumerate(cut):
                    if b:
                        for j in bits(z[i]): nb[j]&=~b
        for j in range(n,len(nb)): nb[j]|=1<<j
        self.c=list(cr(range(n),3))
        ix=self.ix={C:i for i,C in enumerate(self.c)}
        step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
        self.mv=[tuple(sorted({ix[tuple(sorted(d))] for d in product(*(step[v] for v in C))})) for C in self.c]
        self.T=[self.full&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.c]
        self.req=[(ix[C],r) for C,r in req]
        self.live=self.run(self.full,False)
    def run(self,allow,proof):
        T=[b&allow for b in self.T]
        hist=[T]
        while True:
            if 0 in T or any(not(T[i]>>r&1) for i,r in self.req): break
            ds={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=self.nb[v]
                    if z==self.full: break
                ds[b]=z
            D=[ds[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U:
                if not proof: self.T=T
                return True
            T=U
            hist.append(T)
        if not proof: return False
        @lru_cache(None)
        def why(i,v):
            if not (allow>>v&1): return 1<<self.proj[v]
            t=next(t for t,L in enumerate(hist) if not(L[i]>>v&1))
            assert t
            N=self.nb[v]
            opts=[(N&self.T[j],j) for j in self.mv[i] if not(N&hist[t-1][j])]
            b,j=min(opts,key=lambda x:x[0].bit_count())
            z=0
            for w in bits(b): z|=why(j,w)
            return z
        cs=[]
        for i,v in self.req:
            if not T[i]>>v&1: cs.append(why(i,v))
        if not cs:
            i=min((i for i,b in enumerate(T) if not b),key=lambda i:self.T[i].bit_count())
            z=0
            for w in bits(self.T[i]): z|=why(i,w)
            cs.append(z)
        return min(cs,key=int.bit_count)

def roots():
    R={}
    for s in (1,2):
        A,B=tuple(range(s)),tuple(range(s,4))
        h=list(cc(A,2))+list(cc(B,2))
        t=list(cc(range(1,4),2))
        ps=[p for p in permutations(range(4)) if p[0]==0 and set(p[:s])==set(A)]
        for H,T in product(range(1<<len(h)),range(8)):
            e=[h[j] for j in bits(H)]
            u=[t[j] for j in bits(T)]
            def im(E,p,L):
                return sum(1<<L.index(tuple(sorted((p[i],p[j])))) for i,j in E)
            if (H,T)!=min((im(e,p,h),im(u,p,t)) for p in ps): continue
            g=graph(8,list(product(A,B))+e+[(i,4+i) for i in range(4)]
                    +[(4,j) for j in (5,6,7)]+[(4+i,4+j) for i,j in u])
            if not any(code(g,S) in P for S in cc(range(8),6)):
                R.setdefault(g,[]).append((s,H,T))
    return R
def rootreq():
    return [(tuple(j for j in range(4) if j!=i),4+i) for i in range(4)]

def test(g,req,budget=12):
    n=len(g)
    M=Bag(g,req)
    if not M.live: return "parent eliminated",0
    idx={m:i for i,m in enumerate(M.m)}
    alltypes=(1<<len(idx))-1
    var=lambda i:i+1
    with Solver(name='g4') as sat:
        bags=[]
        stats=Counter()
        for j in [-1]+list(range(len(M.m))):
            A=M if j<0 else Bag(add(g,M.m[j]),req)
            guard=[] if j<0 else [-var(j)]
            if not A.live:
                sat.add_clause(guard)
                stats["losing bag"]+=1
                continue
            proj=[-1]*n+([] if j<0 else [j])+[idx[b&((1<<n)-1)] for b in A.m]
            A.proj=proj
            fib=[0]*len(idx)
            for k,t in enumerate(proj):
                if t>=0: fib[t]|=1<<k
            for t,b in enumerate(fib):
                if not b:
                    sat.add_clause(guard+[-var(t)])
                    stats["excluded pair"]+=1
            base=(1<<A.n)-1
            clauses=set()
            for b in list(A.T)+[A.T[d]&A.nb[r] for i,r in A.req for d in A.mv[i]]:
                if not b&base:
                    z=0
                    for k in bits(b): z|=1<<proj[k]
                    if j<0 or not z>>j&1: clauses.add(z)
            keep=[]
            for b in sorted(clauses,key=int.bit_count):
                if not any(c&b==c for c in keep):
                    keep.append(b)
                    sat.add_clause(guard+[var(t) for t in bits(b)])
            stats["support clauses"]+=len(keep)
            bags.append((j,A,fib))
        for t in range(len(idx)): sat.add_clause([var(t),-var(t)])
        sat.set_phases(list(range(1,len(idx)+1)))
        deadline=time.monotonic()+budget
        rounds=0
        while sat.solve():
            X=sum(1<<(z-1) for z in sat.get_model() if z>0)
            missing=alltypes&~X
            anycut=False
            for j,A,fib in bags:
                if j>=0 and not X>>j&1: continue
                forbid=0
                for t in bits(missing): forbid|=fib[t]
                cut=A.run(A.full&~forbid,True)
                if cut is not True:
                    assert cut&~missing==0
                    sat.add_clause(([] if j<0 else [-var(j)])+[var(t) for t in bits(cut)])
                    stats["learned"]+=1
                    anycut=True
            rounds+=1
            if not anycut:
                return "common support (not a graph)",(X.bit_count(),rounds,dict(stats))
            if time.monotonic()>deadline: return "budget unresolved",(rounds,dict(stats))
        return "UNSAT",(rounds,dict(stats))

# CORE_END
start=time.monotonic()
R=roots()
pref=[(1,7,7),(1,0,0),(2,0,0),(1,0,3),(2,0,7)]
for g in sorted(R,key=lambda g: (pref.index(R[g][0]) if R[g][0] in pref else 100,R[g][0])):
    if time.monotonic()-start>257: break
    a=test(g,rootreq(),5)
    print(R[g],a,"elapsed",round(time.monotonic()-start,1),flush=True)
with open(__file__,"rb") as f: data=f.read().split(b"\n# CORE_END")[0]
print("core64",base64.b64encode(zlib.compress(data,9)).decode())
```
