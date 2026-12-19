```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from functools import reduce, lru_cache
from operator import and_
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool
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
        ix=self.ix={C:i for i,C in enumerate(self.c)}
        step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
        self.mv=[tuple({ix[tuple(sorted(d))] for d in product(*(step[v] for v in C))}) for C in self.c]
        T=[self.full&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.c]
        self.req=[(ix[tuple(j for j in range(4) if j!=i)],4+i) for i in range(4)]
        self.live=False
        while 0 not in T and all(T[i]>>r&1 for i,r in self.req):
            ds={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=nb[v]
                    if z==self.full: break
                ds[b]=z
            D=[ds[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U:
                self.live=True
                break
            T=U
        self.T=T

def seed(s,h,t):
    A,B=tuple(range(s)),tuple(range(s,4))
    H=list(cc(A,2))+list(cc(B,2))
    E=list(cc((5,6,7),2))
    return graph(8,list(product(A,B))+[(i,4+i) for i in range(4)]+
                 [(4,i) for i in (5,6,7)]+[H[i] for i in bits(h)]+[E[i] for i in bits(t)])

def paths(g,lim):
    out=set()
    def dfs(v,S,c,l):
        if l==6:
            out.add(S)
            return
        for w in bits(c&g[v]):
            dfs(w,S|1<<w,c&~g[v]&~(1<<w),l+1)
            if len(out)>=lim:break
    for i in range(len(g)):
        dfs(i,1<<i,((1<<len(g))-1)^(1<<i),1)
        if len(out)>=lim: break
    return out

def test(label,seconds):
    start=time.monotonic()
    g=seed(*label)
    M=Bag(g)
    one={}
    for m in M.m:
        A=Bag(add(g,m))
        one[m]=(set(A.m),{C for C,i in A.ix.items() if A.live and A.T[i]&256})
    roles=[]
    for i,r in M.req:
        for j in sorted(M.mv[i]):
            if any(k==j and M.nb[r]>>w&1 for k,w in M.req):continue
            C=M.c[j]
            opts=frozenset(m for t,m in enumerate(M.m,8)
                           if m>>r&1 and M.T[j]>>t&1 and C in one[m][1])
            if not opts:
                return "excluded: no reply", (M.c[i],r,C)
            roles.append((opts,C,r))
    roles.sort(key=lambda t:(len(t[0]),t[1],t[2]))
    kept=[]
    for S,C,r in roles:
        if not any(D==C and T<=S for T,D,_ in kept):kept.append((S,C,r))
    roles=kept[:20]
    pool=IDPool()
    edge=lambda i,j:pool.id(('e',min(i,j),max(i,j)))
    pick=lambda i,m:pool.id(('m',i,m))
    paircache={}
    stat=Counter()
    with Solver(name='g4') as sat:
        for i,(S,C,r) in enumerate(roles,8):
            lits=[pick(i,m) for m in sorted(S)]
            sat.add_clause(lits)
            sat.append_formula(CardEnc.atmost(lits,bound=1,vpool=pool).clauses)
            for m in sorted(S):
                for j in range(8):
                    sat.add_clause([-pick(i,m),edge(i,j) if m>>j&1 else -edge(i,j)])
        pairs=list(cc(range(len(roles)),2))
        for i,j in pairs:
            for a in roles[i][0]:
                for b in roles[j][0]:
                    for e in (0,1):
                        if (b+(e<<8)) not in one[a][0]:
                            sat.add_clause([-pick(i+8,a),-pick(j+8,b),
                                            -edge(i+8,j+8) if e else edge(i+8,j+8)])
        for i,j in pairs:
            v=edge(i+8,j+8)
            sat.add_clause([v,-v])
        rounds=0
        while time.monotonic()-start<seconds:
            if not sat.solve():
                return "UNSAT", (rounds,[len(a) for a,_,_ in roles],dict(stat))
            rounds+=1
            X={x for x in sat.get_model() if x>0}
            ms=[next(m for m in S if pick(i+8,m) in X) for i,(S,_,_) in enumerate(roles)]
            H=g
            for i,a in enumerate(ms):
                H=add(H,a+sum(1<<(8+j) for j in range(i) if edge(i+8,j+8) in X))
            bad=paths(H,60)
            for U in bad:
                sat.add_clause([-edge(i,j) if H[i]>>j&1 else edge(i,j)
                                for i,j in cc(bits(U),2) if j>=8])
            stat["P6 clauses"]+=len(bad)
            cuts=0
            todo=sorted(pairs,key=lambda ij:(
                (ms[ij[0]],ms[ij[1]],int(edge(ij[0]+8,ij[1]+8) in X)) not in paircache,
                len(roles[ij[0]][0])*len(roles[ij[1]][0]),ij))
            fresh=0
            for i,j in todo:
                a,b=ms[i],ms[j]
                e=int(edge(i+8,j+8) in X)
                key=a,b,e
                if key not in paircache:
                    if bad and fresh>=5:break
                    fresh+=1
                    A=Bag(add(add(g,a),b+(e<<8)))
                    S=[{C for C,k in A.ix.items() if A.live and A.T[k]>>w&1}
                       for w in (8,9)]
                    paircache[key]=S
                    stat["pair bags"]+=1
                S=paircache[key]
                if roles[i][1] not in S[0] or roles[j][1] not in S[1]:
                    sat.add_clause([-pick(i+8,a),-pick(j+8,b),
                                    -edge(i+8,j+8) if e else edge(i+8,j+8)])
                    cuts+=1
                if time.monotonic()-start>=seconds:break
            stat["pair pursuit cuts"]+=cuts
            if not cuts and not bad and time.monotonic()-start<seconds:
                return "joint witnesses, NOT evasion",(rounds,ms,dict(stat))
        return "budget unresolved",(rounds,[len(a) for a,_,_ in roles],dict(stat))

# Every reply may be assigned its own fresh vertex: in a true counterexample
# replace each original vertex by a sufficiently large clique of true twins.
# Projecting a legal cop move gives a legal original move; any winning safe
# reply can be lifted to a fresh twin, including a pass. An induced P6 uses
# at most one vertex of each twin clique, so this normalization is sound.
for label in [(1,0,3),(1,0,7),(2,0,3),(2,0,7),(1,7,7),(1,3,0),(2,2,4)]:
    t=time.monotonic()
    print(label,test(label,36),"seconds",round(time.monotonic()-t,1),flush=True)
```
