```python
from itertools import combinations as choose, combinations_with_replacement, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(m):
    while m:
        h = m & -m
        yield h.bit_length()-1
        m ^= h

def seed(e,t):
    E = [(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),(3,4),(3,5),(3,6),(3,7)]
    E += [q for h,q in enumerate(((5,6),(5,7),(6,7))) if e>>h&1]
    if t is not None:
        E += [(0,8),(3,8)]+[(q,8) for h,q in enumerate((4,6,7)) if t>>h&1]
    A = [0]*(8+(t is not None))
    for a,b in E:
        A[a] |= 1<<b
        A[b] |= 1<<a
    return A

def code(A,S):
    return sum((A[a]>>b&1)<<h for h,(a,b) in enumerate(choose(S,2)))

pats,one,two = set(),{},{}
for edges in choose(tuple(choose(range(6),2)),5):
    A = [0]*6
    for a,b in edges:
        A[a] |= 1<<b
        A[b] |= 1<<a
    if sorted(x.bit_count() for x in A) != [1,1,2,2,2,2]:
        continue
    seen = 1
    for _ in range(5):
        for a in tuple(bits(seen)):
            seen |= A[a]
    if seen != 63:
        continue
    pats.add(code(A,range(6)))
    one.setdefault(code(A,range(5)),set()).add(A[5]&31)
    two.setdefault((code(A,range(4)),A[4]&15,A[4]>>5&1),set()).add(A[5]&15)
assert len(pats)==360

@lru_cache(None)
def projections(n,S):
    gs=[0]*(1<<len(S)); idx=[]
    for t in range(1<<n):
        k=sum((t>>j&1)<<h for h,j in enumerate(S))
        gs[k] |= 1<<t
        idx.append(k)
    return gs,idx

def role(t):
    return 'O' if not t&8 else 'Y' if t&1 else 'J' if t&2 else 'B' if t&4 else 'U'

class Horizon:
    def __init__(self,A):
        self.p=IDPool()
        self.s=Solver(name="g4")
        self.true=self.p.id()
        self.s.add_clause([self.true])
        self.n=n=len(A)
        valid=(1<<(1<<n))-2
        for S in choose(range(n),5):
            gs,_=projections(n,S)
            for k in one.get(code(A,S),()):
                valid &= ~gs[k]
        T=[t for t in bits(valid) if role(t)!='U' or t&48==48]
        N=n+len(T)
        bad=[[0]*(1<<n) for _ in range(2)]
        for S in choose(range(n),4):
            gs,idx=projections(n,S)
            c=code(A,S)
            for edge in (0,1):
                f=[sum(gs[u] for u in two.get((c,k,edge),())) for k in range(16)]
                for t in T:
                    bad[edge][t] |= f[idx[t]]
        C=[a|1<<j for j,a in enumerate(A)]
        self.V=V=[self.true]*n+[self.p.id() for _ in T]
        self.terminal=set()
        self.ad=ad=[C[c]|sum(1<<q for q,t in enumerate(T,n) if t>>c&1) for c in range(n)]
        for z,t in enumerate(T,n):
            if role(t)=='O' or bad[1][t]&1==0:
                self.terminal.add(z)
            canmove=t | (1<<z)
            forced=[]
            for q,u in enumerate(T,n):
                if z==q:continue
                c0=not(bad[0][t]>>u&1) and {role(t),role(u)}!={'B','U'}
                c1=not(bad[1][t]>>u&1)
                if c1:
                    canmove |= 1<<q
                    if not c0:forced.append(V[q])
                elif not c0 and z<q:
                    self.s.add_clause([-V[z],-V[q]])
            self.cap(forced,11-t.bit_count(),V[z])
            ad.append(canmove)
        # One unit per distinct selected trace, even if a real extension
        # would have to pay for several copies. No representative cop moves.
        for c in range(n):
            self.cap([V[q] for q,t in enumerate(T,n) if t>>c&1],11-A[c].bit_count())
        Ds=list(combinations_with_replacement(range(n),3))
        self.safe={F:((1<<N)-1)&~(ad[F[0]]|ad[F[1]]|ad[F[2]]) for F in Ds}
        self.moves={D:sorted({tuple(sorted(f)) for f in product(*(bits(C[c]) for c in D))}) for D in Ds}
        self.W={};self.G={};self.orcache={};self.andcache={}
        self.roots=[((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7)]
        if n==9:self.roots.append(((1,2,5),8))

    def cap(self,ls,k,g=None):
        if k<0:self.s.add_clause([] if g is None else [-g])
        elif len(ls)>k:
            for c in CardEnc.atmost(ls,bound=k,vpool=self.p).clauses:
                self.s.add_clause(c if g is None else [-g]+c)
    def gate(self,ls,conj):
        T=self.true
        x=frozenset(ls)
        if (-T if conj else T) in x:return -T if conj else T
        x=x-{T if conj else -T}
        if not x:return T if conj else -T
        if len(x)==1:return next(iter(x))
        C=self.andcache if conj else self.orcache
        if x not in C:
            g=self.p.id();C[x]=g
            if conj:
                for q in x:self.s.add_clause([-g,q])
            else:self.s.add_clause([-g]+sorted(x))
        return C[x]
    def replies(self,d,F,mask):
        k=d,F,mask
        if k not in self.G:
            if d==0 and mask&((1<<self.n)-1):v=self.true
            else:v=self.gate((self.win(d,F,z) for z in bits(mask)),False)
            self.G[k]=v
        return self.G[k]
    def win(self,d,D,z):
        if not d or z in self.terminal:return self.V[z]
        k=d,D,z
        if k not in self.W:
            req=[self.V[z]]
            for F in self.moves[D]:
                v=self.replies(d-1,F,self.ad[z]&self.safe[F])
                if v==-self.true:
                    req=[v];break
                req.append(v)
            self.W[k]=self.gate(req,True)
        return self.W[k]
    def run(self,end):
        history=[]
        for d in range(1,6):
            if monotonic()>=end:break
            for D,z in self.roots:self.s.add_clause([self.win(d,D,z)])
            ok=None
            while monotonic()<end and ok is None:
                self.s.conf_budget(3000);ok=self.s.solve_limited()
            history.append('?' if ok is None else 'S' if ok else 'U')
            if ok is not True:break
        return ''.join(history)

start=monotonic()
cases=[(e,t) for e in range(8) for t in (range(8) if e&2 else [None])
       if not any(code(seed(e,t),S) in pats for S in choose(range(len(seed(e,t))),6))]
assert len(cases)==14
print("Short-horizon audit: cops move only on the seed, copies are free, non-forced inter-trace edges may differ by move.",flush=True)
for ix,(e,t) in enumerate(cases):
    P=Horizon(seed(e,t))
    try:
        hist=P.run(min(start+270,monotonic()+14))
        print((e,t),hist,"(one character per horizon, starting at 1)",flush=True)
    finally:
        P.s.delete()
        del P
print("Elapsed",round(monotonic()-start,2))
```
