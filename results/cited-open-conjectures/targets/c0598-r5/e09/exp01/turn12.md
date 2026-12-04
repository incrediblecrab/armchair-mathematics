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
for path in permutations(range(6)):
    if path[0]<path[-1]:
        g=graph(6,zip(path,path[1:]))
        P.add(code(g,range(6)))
        B5[code(g,range(5))].add(g[5]&31)
        if g[4]&32:B4[code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(P)==360
@lru_cache(None)
def planes(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
def groups(p,S,f):
    z=[f]
    for v in S:z=[a&~p[v] for a in z]+[a&p[v] for a in z]
    return z
@lru_cache(None)
def coords(n):
    C=list(cr(range(n),3))
    return C,{c:i for i,c in enumerate(C)}

class Bag:
    def __init__(self,g):
        n=self.n=len(g)
        p=planes(n)
        f=(1<<(1<<n))-1
        ok=p[0]|p[1]|p[2]|p[3]
        for S in cc(range(n),5):
            d=B5[code(g,S)]
            if d:
                z=groups(p,S,f)
                for b in d:ok&=~z[b]
        self.m=list(bits(ok))
        out=((1<<len(self.m))-1)<<n
        self.F=out|((1<<n)-1)
        con=[sum(1<<(n+j) for j,m in enumerate(self.m) if m>>v&1) for v in range(n)]
        nb=self.nb=[a|1<<i|con[i] for i,a in enumerate(g)]+[b|out for b in self.m]
        for S in cc(range(n),4):
            d=B4[code(g,S)]
            if d:
                z=groups(con,S,out)
                cut=[0]*16
                for a,b in d:cut[a]|=z[b]
                for i,b in enumerate(cut):
                    if b:
                        for j in bits(z[i]):nb[j]&=~b
        for j in range(n,len(nb)):nb[j]|=1<<j
        self.C,self.ix=coords(n)
        steps=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
        self.mv=[tuple({self.ix[tuple(sorted(d))] for d in product(*(steps[v] for v in c))}) for c in self.C]
        self.T=[self.F&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.C]
    def close(self,T,req):
        while 0 not in T and all(T[i]>>r&1 for i,r in req):
            ds={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=self.nb[v]
                    if z==self.F:break
                ds[b]=z
            D=[ds[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U:return T
            T=U
        return None

def seed(s,h,t):
    A,B=tuple(range(s)),tuple(range(s,4))
    H=list(cc(A,2))+list(cc(B,2))
    E=list(cc((5,6,7),2))
    return graph(8,list(product(A,B))+[(i,4+i) for i in range(4)]
                 +[(4,i) for i in (5,6,7)]+[H[i] for i in bits(h)]+[E[i] for i in bits(t)])
R0=[(tuple(j for j in range(4) if j!=i),4+i) for i in range(4)]

def check(g,R,budget):
    start=time.monotonic()
    n=len(g)
    M=Bag(g)
    idx={m:j for j,m in enumerate(M.m)}
    k=len(idx)
    req=[(M.ix[C],r) for C,r in R]
    T=M.close(M.T,req)
    if T is None:return "UNSAT at parent",{}
    # X[b] means a vertex of type b exists. W[C,b] means at least one
    # such vertex wins at C; never assume the same representative wins
    # at two different C's. Named states have their own W variable too.
    st={}
    nxt=k+1
    for i,b in enumerate(T):
        for v in bits(b):
            st[i,v]=nxt
            nxt+=1
    stats=Counter()
    with Solver(name='g4') as sat:
        for i,r in req:sat.add_clause([st[i,r]])
        for (i,v),w in st.items():
            if v>=n:sat.add_clause([-w,v-n+1])
        def minimalclauses(L,guard):
            keep=[]
            for b in sorted(set(L),key=lambda x:(x.bit_count(),x)):
                if not any(a&b==a for a in keep):
                    keep.append(b)
                    sat.add_clause(guard+list(bits(b)))
            return len(keep)
        # Exact necessary parent-state closure, including all mobile moves.
        for j,b in enumerate(T):sat.add_clause([st[j,v] for v in bits(b)])
        for (i,v),w in st.items():
            for j in M.mv[i]:
                opts=T[j]&M.nb[v]
                if j==i:continue
                sat.add_clause([-w]+[st[j,r] for r in bits(opts)])
        stats["parent W variables"]=len(st)
        for t,m in enumerate(M.m):
            A=Bag(add(g,m))
            guard=[-t-1]
            reqA=[(A.ix[C],r) for C,r in R]
            U=A.close(A.T,reqA)
            if U is None:
                sat.add_clause(guard)
                stats["losing children"]+=1
                continue
            proj=list(range(n))+[n+t]+[n+idx[b&((1<<n)-1)] for b in A.m]
            present=set(proj)
            for x in range(n,n+k):
                if x not in present:sat.add_clause(guard+[-(x-n+1)])
            I=[A.ix[C] for C in M.C]
            # Every globally winning parent state needs some winning lift
            # in every present child. A lift to an unnamed type requires
            # the presence of its projected type, already implied by W.
            for i,j in enumerate(I):
                cover={proj[v] for v in bits(U[j])}
                for v in bits(T[i]):
                    if v not in cover:sat.add_clause(guard+[-st[i,v]])
            # If t is winning at C, instantiate THAT witness as the child.
            # Its moves to old cop configurations must have winning replies
            # that project to W, even when both anchors move simultaneously.
            for i,j in enumerate(I):
                w=st.get((i,n+t))
                if w is None:continue
                if not U[j]>>n&1:
                    sat.add_clause([-w])
                    continue
                for h in M.mv[i]:
                    if h==i:continue
                    Z=A.nb[n]&U[I[h]]
                    choices={st[h,proj[v]] for v in bits(Z) if (h,proj[v]) in st}
                    sat.add_clause([-w]+sorted(choices))
            # Required named robber states persist even if the opening uses
            # the new cop position; these replies need present types.
            L=[]
            named=(1<<A.n)-1
            for b in list(U)+[U[j]&A.nb[r] for i,r in reqA for j in A.mv[i]]:
                if not b&named:
                    L.append(sum(1<<x for x in {proj[v]-n+1 for v in bits(b)}))
            stats["child support clauses"]+=minimalclauses(L,guard)
        if not sat.solve():return "UNSAT after state coupling",dict(stats)
        # Instantiate pair flags from models. Only exclusion cuts proved on
        # all pair incidences block coexistence of the two actual witnesses.
        done=set()
        while time.monotonic()-start<budget:
            X=set(v for v in sat.get_model() if v>0)
            selected=[i for i in range(k) if i+1 in X]
            pairs=sorted((i,j) for i,j in cc(selected,2) if (i,j) not in done)
            pairs.sort(key=lambda t:(
                (M.m[t[0]]&15).bit_count()+(M.m[t[1]]&15).bit_count(),
                -sum(st.get((h,n+v),-1) in X for v in t for h in range(len(T))),
                t))
            if not pairs:return "pair relaxation survives, NOT evasion",dict(stats)
            for i,j in pairs[:24]:
                done.add((i,j))
                good=[]
                for e in (0,1):
                    H=add(add(g,M.m[i]),M.m[j]+(e<<n))
                    if any(code(H,(*S,n,n+1)) in P for S in cc(range(n),4)):continue
                    B=Bag(H)
                    rr=[(B.ix[C],r) for C,r in R]
                    V=B.close(B.T,rr)
                    if V is not None:good.append((B,V))
                guard=[-i-1,-j-1]
                if not good:
                    sat.add_clause(guard)
                    stats["pair incompatibilities"]+=1
                else:
                    # For a winning vertex of type i and any present j,
                    # at least one pair incidence must admit that state.
                    for x,vertex,other in [(i,n,j),(j,n+1,i)]:
                        for h,C in enumerate(M.C):
                            w=st.get((h,n+x))
                            if w is not None and not any(V[B.ix[C]]>>vertex&1 for B,V in good):
                                sat.add_clause([-w,-other-1])
                                stats["pair W cuts"]+=1
                stats["pairs"]+=1
                if time.monotonic()-start>=budget:break
            if not sat.solve():return "UNSAT after pair coupling",dict(stats)
        return "budget unresolved",dict(stats)

# These moves had a unique reply in the parent/child refinement in turn 4.
jobs=[((1,0,3),(0,2,4),234),((2,0,3),(0,2,4),234),
      ((2,0,7),(0,2,4),234),((1,3,3),(0,2,4),234),
      ((1,3,5),(0,3,4),230),((2,2,4),(1,2,6),185)]
for label,D,m in jobs:
    g=add(seed(*label),m)
    assert not any(code(g,S) in P for S in cc(range(9),6))
    t=time.monotonic()
    print(label,"forced",D,m,check(g,R0+[(D,8)],41),
          "seconds",round(time.monotonic()-t,1),flush=True)
```
