```python
from itertools import combinations as cb, combinations_with_replacement as cwr, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def bits(x):
    while x:
        h=x&-x
        yield h.bit_length()-1
        x^=h

def seed(e,t):
    E=[(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),(3,4),(3,5),(3,6),(3,7)]
    E += [p for h,p in enumerate([(5,6),(5,7),(6,7)]) if e>>h&1]
    if t is not None:
        E += [(0,8),(3,8)]+[(j,8) for h,j in enumerate((4,6,7)) if t>>h&1]
    A=[0]*(8+(t is not None))
    for i,j in E:A[i]|=1<<j;A[j]|=1<<i
    return A

def edgecode(A,S):
    return sum((A[i]>>j&1)<<h for h,(i,j) in enumerate(cb(S,2)))

# Independently recognize P6 by the degree sequence AND connectivity.
pats=set();one={};two={}
for edges in cb(list(cb(range(6),2)),5):
    A=[0]*6
    for i,j in edges:A[i]|=1<<j;A[j]|=1<<i
    if sorted(x.bit_count() for x in A)!=[1,1,2,2,2,2]:continue
    seen=1
    for _ in range(5):
        for i in list(bits(seen)):seen|=A[i]
    if seen!=63:continue
    pats.add(edgecode(A,range(6)))
    one.setdefault(edgecode(A,range(5)),set()).add(A[5]&31)
    two.setdefault((edgecode(A,range(4)),A[4]&15,A[4]>>5&1),set()).add(A[5]&15)
assert len(pats)==360

@lru_cache(None)
def projections(n,S):
    g=[0]*(1<<len(S));v=[]
    for t in range(1<<n):
        h=sum((t>>j&1)<<k for k,j in enumerate(S))
        g[h]|=1<<t;v.append(h)
    return g,v

def role(t):
    if not t&8:return 'O'
    if t&1:return 'Y'
    if t&2:return 'J'
    if t&4:return 'B'
    return 'U'

class Relax:
    def __init__(self,A):
        self.A=A;self.n=n=len(A);self.p=IDPool()
        self.form=[];self.s=Solver(name="g4");self.W={};self.cuts=set()
        self.true=self.p.id();self.add([self.true])
        valid=(1<<(1<<n))-2
        for S in cb(range(n),5):
            g,_=projections(n,S)
            for k in one.get(edgecode(A,S),()):valid&=~g[k]
        T=[t for t in bits(valid) if role(t)!='U' or t&48==48]
        self.T=T;self.V=V={t:self.p.id() for t in T};self.dup=B={t:self.p.id() for t in T}
        bad=[[0]*(1<<n) for _ in range(2)]
        for S in cb(range(n),4):
            g,inds=projections(n,S);c=edgecode(A,S)
            for a in range(2):
                f=[sum(g[h] for h in two.get((c,k,a),())) for k in range(16)]
                for t in T:bad[a][t]|=f[inds[t]]
        C=[a|1<<j for j,a in enumerate(A)]
        universe=(1<<n)-1|sum(1<<(n+t) for t in T)
        self.ad={i:C[i]|sum(1<<(n+t) for t in T if t>>i&1) for i in range(n)}
        self.avoid={i:universe^self.ad[i] for i in range(n)}
        self.term=set()
        for t in T:
            self.add([-B[t],V[t]])
            if role(t)=='O' or bad[1][t]&1==0:self.term.add(n+t)
            maybe=t|1<<(n+t);avoids=((1<<n)-1)^t;forced=[]
            for u in T:
                can0=not(bad[0][t]>>u&1) and {role(t),role(u)}!={'B','U'}
                can1=not(bad[1][t]>>u&1)
                if can0:avoids|=1<<(n+u)
                if can1:maybe|=1<<(n+u)
                if not(can0 or can1):
                    if u==t:self.add([-B[t]])
                    elif t<u:self.add([-V[t],-V[u]])
                if can1 and not can0 and u!=t:forced.extend([V[u],B[u]])
            self.cap(forced,11-t.bit_count(),V[t])
            self.ad[n+t]=maybe;self.avoid[n+t]=avoids
        for i in range(n):
            self.cap([l for t in T if t>>i&1 for l in (V[t],B[t])],11-A[i].bit_count())
        self.moves={D:sorted({tuple(sorted(f)) for f in product(*(bits(C[c]) for c in D))})
                    for D in cwr(range(n),3)}
        self.safe={F:self.avoid[F[0]]&self.avoid[F[1]]&self.avoid[F[2]] for F in self.moves}
        self.roots=[((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7)]
        if n==9:self.roots.append(((1,2,5),8))
        for D,z in self.roots:self.add([self.w(D,z)])
    def add(self,c):
        c=list(c);self.form.append(c);self.s.add_clause(c)
    def cap(self,ls,k,gate=None):
        if len(ls)<=k:return
        for c in CardEnc.atmost(ls,bound=k,vpool=self.p).clauses:
            self.add(c if gate is None else [-gate]+c)
    def w(self,D,z):
        if z in self.term:return self.V[z-self.n]
        key=(D,z)
        if key not in self.W:
            h=self.p.id();self.W[key]=h
            if z>=self.n:self.add([-h,self.V[z-self.n]])
        return self.W[key]
    def challenge(self,M):
        n=self.n;active=list(range(n))+[n+t for t in self.T if self.V[t] in M and role(t)!='O']
        for D,z in self.roots:
            for F in product(*[[q for q in active if self.ad[c]>>q&1] for c in D]):
                if max(F)<n:continue
                allowed=self.ad[z]&self.avoid[F[0]]&self.avoid[F[1]]&self.avoid[F[2]]
                if allowed&((1<<n)-1):continue
                reply=[self.dup[q-n] if q in F else self.V[q-n] for q in bits(allowed)]
                if any(v in M for v in reply):continue
                self.add([-self.V[q-n] for q in F if q>=n]+reply)
                return True
        return False
    def addgame(self,M):
        hits=0
        for (D,z),w in list(self.W.items()):
            if w not in M:continue
            for F in self.moves[D]:
                k=D,z,F
                if k in self.cuts:continue
                reply=[self.w(F,q) for q in bits(self.ad[z]&self.safe[F])]
                if any(h in M for h in reply):continue
                self.add([-w]+reply);self.cuts.add(k);hits+=1
                break
            if hits==40:break
        return hits
    def run(self,end):
        models=0
        while monotonic()<end:
            self.s.conf_budget(600);v=self.s.solve_limited()
            if v is None:continue
            if not v:return 'U',models
            M=set(self.s.get_model());models+=1
            if not self.challenge(M) and not self.addgame(M):return 'R',models
        return '?',models

# Replay each exclusion using a fresh static solver; independently check
# every proof addition by reverse unit propagation (deletions may be ignored).
def certify(form):
    with Solver(name='g4',bootstrap_with=form,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof() or []
    with Solver(name='m22',bootstrap_with=form) as ck:
        # Minisat's propagate() can return an empty trail for an already
        # inconsistent root; test root inconsistency explicitly via a
        # separate watched-literal unit propagation for the final clause.
        work=[list(c) for c in form]
        adds=0
        for line in proof:
            if line.startswith('d'):continue
            lits=list(map(int,line.split()))
            if not lits:continue
            assert lits[-1]==0
            c=lits[:-1]
            if not c:break
            valid,_=ck.propagate(assumptions=[-l for l in c])
            if valid: return ("static-UNSAT; non-RUP step",adds)
            ck.add_clause(c);work.append(c);adds+=1
    from collections import defaultdict,deque
    occ=defaultdict(list);left=list(map(len,work));Q=deque()
    for i,c in enumerate(work):
        if not c:return ('RUP',adds)
        if len(c)==1:Q.append(c[0])
        for a in c:occ[a].append(i)
    val=set()
    while Q:
        a=Q.popleft()
        if -a in val:return ('RUP',adds)
        if a in val:continue
        val.add(a)
        for i in occ[-a]:
            left[i]-=1
            if left[i]==0:return ('RUP',adds)
            if left[i]==1:
                last=next(l for l in work[i] if -l not in val)
                Q.append(last)
    return ('static-UNSAT; no root UP conflict',adds)

st=monotonic()
cases=[(e,t) for e in range(8) for t in (range(8) if e&2 else [None])
       if not any(edgecode(seed(e,t),S) in pats for S in cb(range(len(seed(e,t))),6))]
assert len(cases)==14
print("Independent two-trace relaxation. No representative-edge variables; all individually possible transitions between selected traces are granted.",flush=True)
for ix,(e,t) in enumerate(cases):
    P=Relax(seed(e,t))
    try:
        v,m=P.run(min(st+270,monotonic()+14))
        cert=certify(P.form) if v=='U' else None
        print((e,t),v,"models",m,"clauses",len(P.form),"certificate",cert,flush=True)
    finally:P.s.delete()
print("Elapsed",round(monotonic()-st,2))
```
