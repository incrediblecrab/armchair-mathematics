```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from functools import reduce, lru_cache
from operator import and_
from collections import Counter
import time, zlib, base64

def bits(x):
    while x:
        a=x&-x
        yield a.bit_length()-1
        x-=a

def graph(n,E):
    g=[0]*n
    for i,j in E:
        g[i]|=1<<j
        g[j]|=1<<i
    return tuple(g)

def add(g,m):
    return tuple(b|((m>>i&1)<<len(g)) for i,b in enumerate(g))+(m,)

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
    def __init__(self,g):
        self.g=g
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
        self.ix={C:i for i,C in enumerate(self.c)}
        step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
        self.mv=[tuple(sorted({self.ix[tuple(sorted(d))] for d in product(*(step[v] for v in C))})) for C in self.c]
        self.T=[self.full&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.c]
    def solve(self,req):
        T=self.T
        while True:
            if 0 in T or any(not(T[i]>>r&1) for i,r in req):
                return False
            ds={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=self.nb[v]
                    if z==self.full: break
                ds[b]=z
            D=[ds[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U: return True
            T=self.T=U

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

def lift(b,fib):
    z=0
    for v in bits(b): z|=fib[v]
    return z

def refine(g,req,cap=100):
    M=Bag(g)
    n=len(g)
    need=[(M.ix[C],r) for C,r in req]
    if not M.solve(need): return "eliminated",[],[]
    kids={}
    index={m:n+i for i,m in enumerate(M.m)}
    alive=M.full
    hist=[]
    for j,m in enumerate(M.m,n):
        A=Bag(add(g,m))
        z=[(A.ix[C],r) for C,r in req]
        if not A.solve(z):
            alive&=~(1<<j)
            continue
        fib=[1<<i if i<n else 0 for i in range(len(M.nb))]
        fib[j]=1<<n
        for k,b in enumerate(A.m,n+1): fib[index[b&((1<<n)-1)]]|=1<<k
        kids[j]=(A,z,fib)
    hist.append((len(kids),sum(b.bit_count() for b in M.T)))
    I=([next(iter(kids.values()))[0].ix[C] for C in M.c] if kids else [])
    for rnd in range(cap):
        before=(alive,tuple(M.T))
        M.T=[b&alive for b in M.T]
        for j,(A,z,fib) in kids.items():
            for i,k in enumerate(I):
                if not A.T[k]>>n&1: M.T[i]&=~(1<<j)
        if not M.solve(need): return "eliminated",hist,[]
        for j,(A,z,fib) in list(kids.items()):
            vmask=lift(alive,fib)
            A.T=[b&vmask for b in A.T]
            cache={}
            for i,k in enumerate(I):
                b=M.T[i]
                if b not in cache: cache[b]=lift(b,fib)
                A.T[k]&=cache[b]
            if not A.solve(z):
                del kids[j]
                alive&=~(1<<j)
        hist.append((len(kids),sum(b.bit_count() for b in M.T)))
        if before==(alive,tuple(M.T)):
            # One further collection handles changes made in the last child sweep.
            if all(not(M.T[i]>>j&1) or A.T[k]>>n&1
                   for j,(A,z,fib) in kids.items() for i,k in enumerate(I)):
                break
    choices=[]
    needed=[0]*len(M.c)
    for i,r in need: needed[i]|=1<<r
    for i,r in need:
        for j in M.mv[i]:
            b=M.nb[r]&M.T[j]
            if not b&needed[j]:
                choices.append((b.bit_count(),M.c[i],r,M.c[j],tuple(v if v<n else ~M.m[v-n] for v in bits(b))))
    return "unresolved",hist,min(choices) if choices else []

# CORE_END
start=time.monotonic()
R=roots()
order=sorted(R,key=lambda g:(R[g][0] not in [(1,7,7),(1,0,0),(2,0,0)],R[g][0]))
for g in order:
    if time.monotonic()-start>235:
        print("remaining roots not run"); break
    status,hist,ob=refine(g,rootreq())
    print(R[g],status,hist,"obligation",ob,"elapsed",round(time.monotonic()-start,1),flush=True)
try:
    with open(__file__,"rb") as f: data=f.read().split(b"\n# CORE_END")[0]
    print("reusable core",base64.b85encode(zlib.compress(data,9)).decode())
except NameError:
    pass
```
