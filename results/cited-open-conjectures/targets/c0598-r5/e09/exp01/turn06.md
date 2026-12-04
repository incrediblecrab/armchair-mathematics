```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from functools import reduce, lru_cache
from operator import and_
from collections import Counter
from pysat.solvers import Solver
import time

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
    def __init__(self,g):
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
        ix={C:i for i,C in enumerate(self.c)}
        step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
        self.mv=[tuple({ix[tuple(sorted(d))] for d in product(*(step[v] for v in C))}) for C in self.c]
        self.T=[self.full&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.c]
        self.req=[(ix[tuple(j for j in range(4) if j!=i)],4+i) for i in range(4)]
        self.live=self.solve()
    def solve(self):
        T=self.T
        while 0 not in T and all(T[i]>>r&1 for i,r in self.req):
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
                self.T=T
                return True
            T=U
        return False

def seed(s,h,t):
    A,B=tuple(range(s)),tuple(range(s,4))
    H=list(cc(A,2))+list(cc(B,2))
    E=list(cc((5,6,7),2))
    return graph(8,list(product(A,B))+[(i,4+i) for i in range(4)]+
                 [(4,i) for i in (5,6,7)]+[H[i] for i in bits(h)]+[E[i] for i in bits(t)])

def paths(g,limit):
    found={}
    def dfs(p,cand):
        if len(p)==6:
            found.setdefault(tuple(sorted(p)),p)
            return
        for y in bits(cand&g[p[-1]]):
            dfs(p+(y,),cand&~g[p[-1]]&~(1<<y))
            if len(found)>=limit: break
    for i in range(len(g)):
        dfs((i,),((1<<len(g))-1)^(1<<i))
        if len(found)>=limit: break
    return found

def experiment(label,seconds):
    start=time.monotonic()
    g=seed(*label)
    assert not paths(g,1)
    M=Bag(g)
    m=M.m
    k=len(m)
    ix={b:i for i,b in enumerate(m)}
    pos=lambda i:1+i
    def edge(i,j):
        if i>j:i,j=j,i
        assert i<j
        return k+1+j*(j-1)//2+i
    stats=Counter()
    done=set()
    with Solver(name='g4') as sat:
        def install(A,guard):
            if not A.live:
                sat.add_clause(guard)
                stats["losing bags"]+=1
                return
            base=(1<<A.n)-1
            pj=[ix[b&255] for b in A.m]
            raw={b for b in A.T if not b&base}
            for i,r in A.req:
                for d in A.mv[i]:
                    b=A.T[d]&A.nb[r]
                    if not b&base:raw.add(b)
            clauses=set()
            for b in raw:
                z=0
                for j in bits(b>>A.n):z|=1<<pj[j]
                clauses.add(z)
            keep=[]
            for b in sorted(clauses,key=lambda b:(b.bit_count(),b)):
                if not any(a&b==a for a in keep):
                    keep.append(b)
                    sat.add_clause(guard+[pos(i) for i in bits(b)])
            stats["support clauses"]+=len(keep)
        install(M,[])
        for i,b in enumerate(m):
            A=Bag(add(g,b))
            install(A,[-pos(i)])
            opts=set(A.m)
            for j in range(i+1,k):
                guard=[-pos(i),-pos(j)]
                if m[j] not in opts:sat.add_clause(guard+[edge(i,j)])
                if m[j]+256 not in opts:sat.add_clause(guard+[-edge(i,j)])
        sat.set_phases([-pos(i) for i in range(k)])
        rounds=0
        while time.monotonic()-start<seconds and sat.solve():
            rounds+=1
            X={x for x in sat.get_model() if x>0}
            S=[i for i in range(k) if pos(i) in X]
            H=g
            for z,i in enumerate(S):
                H=add(H,m[i]+sum(1<<(8+w) for w,j in enumerate(S[:z]) if edge(i,j) in X))
            obstruction=paths(H,60)
            for vs in obstruction:
                I=[S[v-8] for v in vs if v>=8]
                assert len(I)>=3
                sat.add_clause([-pos(i) for i in I]+
                               [-edge(i,j) if edge(i,j) in X else edge(i,j) for i,j in cc(I,2)])
            stats["transversal P6 cuts"]+=len(obstruction)
            pairs=[(i,j,int(edge(i,j) in X)) for i,j in cc(S,2)]
            pairs=[p for p in pairs if p not in done]
            # Sparse pair types tend to give the most restrictive pursuit replies.
            pairs.sort(key=lambda t:((m[t[0]]&15).bit_count()+(m[t[1]]&15).bit_count(),
                                     (m[t[0]]^m[t[1]]).bit_count(),t))
            take=pairs[:(4 if obstruction else 40)]
            killed=False
            for i,j,e in take:
                H2=add(add(g,m[i]),m[j]+(e<<8))
                A=Bag(H2)
                guard=[-pos(i),-pos(j),-edge(i,j) if e else edge(i,j)]
                install(A,guard)
                done.add((i,j,e))
                if not A.live:
                    killed=True
                    break
                if time.monotonic()-start>=seconds:break
            if not obstruction and not pairs:
                print(label,"transversal survives necessary tests; NOT evasion",
                      "selected",len(S),"rounds",rounds,"pair bags",len(done),dict(stats),flush=True)
                return
        status="budget; unresolved" if time.monotonic()-start>=seconds else "UNSAT"
        print(label,status,"rounds",rounds,"pair bags",len(done),dict(stats),flush=True)

for label in [(1,0,3),(1,0,7),(2,0,0),(2,0,7),(1,7,7)]:
    experiment(label,51)
```
