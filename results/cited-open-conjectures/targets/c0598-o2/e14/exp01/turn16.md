```python
from itertools import combinations as pairs, combinations_with_replacement as triples, product
from functools import lru_cache
from collections import Counter, defaultdict, deque
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(x):
    while x:
        h=x&-x
        yield h.bit_length()-1
        x^=h

def code(A,S):
    return sum(((A[i]>>j)&1)<<h for h,(i,j) in enumerate(pairs(S,2)))

def seed(e,t):
    E=[(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),(3,4),(3,5),(3,6),(3,7)]
    E += [p for h,p in enumerate(((5,6),(5,7),(6,7))) if e>>h&1]
    E += [(0,8),(3,8)]+[(j,8) for h,j in enumerate((4,6,7)) if t>>h&1]
    A=[0]*9
    for i,j in E:A[i]|=1<<j;A[j]|=1<<i
    return A

one={};two={};pats=set()
for es in pairs(list(pairs(range(6),2)),5):
    A=[0]*6
    for i,j in es:A[i]|=1<<j;A[j]|=1<<i
    if sorted(x.bit_count() for x in A)!=[1,1,2,2,2,2]:continue
    seen=1
    for _ in range(5):
        for i in tuple(bits(seen)):seen|=A[i]
    if seen!=63:continue
    pats.add(code(A,range(6)))
    one.setdefault(code(A,range(5)),set()).add(A[5]&31)
    two.setdefault((code(A,range(4)),A[4]&15,A[4]>>5&1),set()).add(A[5]&15)
assert len(pats)==360

@lru_cache(None)
def projections(S):
    gs=[0]*(1<<len(S));ind=[]
    for t in range(512):
        k=sum(((t>>j)&1)<<i for i,j in enumerate(S))
        gs[k]|=1<<t;ind.append(k)
    return gs,ind

def role(t):
    return 'O' if not t&8 else 'Y' if t&1 else 'J' if t&2 else 'B' if t&4 else 'U'

class Audit:
    def __init__(self,A):
        assert not any(code(A,S) in pats for S in pairs(range(9),6))
        self.A=A;self.p=IDPool();self.f=[];self.s=Solver(name="g4")
        valid=(1<<512)-2
        for S in pairs(range(9),5):
            g,_=projections(S)
            for k in one.get(code(A,S),()):valid&=~g[k]
        T=[t for t in bits(valid) if role(t)!='U' or t&48==48]
        self.T=T;self.N=N=9+len(T)
        bad=[[0]*512 for _ in range(2)]
        for S in pairs(range(9),4):
            g,ind=projections(S);e4=code(A,S)
            for edge in (0,1):
                f=[sum(g[h] for h in two.get((e4,k,edge),())) for k in range(16)]
                for t in T:bad[edge][t]|=f[ind[t]]
        C=[a|1<<z for z,a in enumerate(A)]
        U=(1<<N)-1
        self.V=V=[0]*9+[self.p.id() for _ in T]
        self.B=B=[0]*9+[self.p.id() for _ in T]
        self.ad=ad=[C[c]|sum(1<<q for q,t in enumerate(T,9) if t>>c&1) for c in range(9)]
        self.avoid=avoid=[U^m for m in ad]
        self.patch=511|sum(1<<q for q,t in enumerate(T,9) if t&8)
        terminal=set()
        for z,t in enumerate(T,9):
            self.add([-B[z],V[z]])
            if role(t)=='O' or bad[1][t]&1==0:terminal.add(z)
            canmove=t|1<<z;canavoid=511^t;forced=[]
            for q,u in enumerate(T,9):
                c0=not(bad[0][t]>>u&1) and {role(t),role(u)}!={'B','U'}
                c1=not(bad[1][t]>>u&1)
                if c0:canavoid|=1<<q
                if c1:canmove|=1<<q
                if not(c0 or c1):
                    if z==q:self.add([-B[z]])
                    elif z<q:self.add([-V[z],-V[q]])
                if c1 and not c0 and z!=q:forced.extend([V[q],B[q]])
            self.cap(forced,11-t.bit_count(),V[z])
            ad.append(canmove);avoid.append(canavoid)
        for z,a in enumerate(A):
            self.cap([l for q,t in enumerate(T,9) if t>>z&1 for l in (V[q],B[q])],11-a.bit_count())
        Ds=list(triples(range(9),3))
        self.safe=safe={D:avoid[D[0]]&avoid[D[1]]&avoid[D[2]] for D in Ds}
        moves={D:sorted({tuple(sorted(f)) for f in product(*(bits(C[c]) for c in D))}) for D in Ds}
        # Exact fixed-point encoding of the relaxed game on the named cops:
        # w[D,z] implies a reply for every move. The existential set of w's
        # can contain the roots exactly when the greatest fixed point does.
        w={D:{z:(V[z] if z in terminal else self.p.id()) for z in bits(safe[D])} for D in Ds}
        for D in Ds:
            for z,h in w[D].items():
                if z>=9 and z not in terminal:self.add([-h,V[z]])
        self.roots=[((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7),((1,2,5),8)]
        for D,z in self.roots:self.add([w[D][z]])
        gates={}
        for D in Ds:
            for z,h in w[D].items():
                if z in terminal:continue
                for F in moves[D]:
                    if D==F:continue
                    mask=ad[z]&safe[F]
                    if not mask:self.add([-h]);break
                    key=F,mask
                    if key not in gates:
                        opts=[w[F][q] for q in bits(mask)]
                        if len(opts)==1:gates[key]=opts[0]
                        else:
                            g=self.p.id();gates[key]=g;self.add([-g]+opts)
                    self.add([-h,gates[key]])

    def add(self,c):
        self.f.append(c);self.s.add_clause(c)
    def cap(self,ls,k,g=None):
        if k<0:self.add([] if g is None else [-g])
        elif len(ls)>k:
            for c in CardEnc.atmost(ls,bound=k,vpool=self.p).clauses:
                self.add(c if g is None else [-g]+c)
    def run(self,end):
        models=cuts=0;named=511
        while monotonic()<end:
            self.s.conf_budget(3000);val=self.s.solve_limited()
            if val is None:continue
            if val is False:return 'U',models,cuts
            M=set(self.s.get_model());models+=1
            active=named|sum(1<<q for q in range(9,self.N) if self.V[q] in M)
            multi=sum(1<<q for q in range(9,self.N) if self.B[q] in M)
            added=set()
            for D,z in self.roots:
                for F in product(*(bits(self.ad[c]&active&self.patch) for c in D)):
                    if max(F)<9:continue
                    opts=self.ad[z]&self.avoid[F[0]]&self.avoid[F[1]]&self.avoid[F[2]]
                    occupied=sum(1<<c for c in set(F) if c>=9)
                    if opts&active&(~occupied|multi):continue
                    clause=tuple(sorted({-self.V[c] for c in F if c>=9}|
                                        {self.B[q] if occupied>>q&1 else self.V[q] for q in bits(opts)}))
                    if clause in added:continue
                    self.add(list(clause));added.add(clause)
                    if len(added)==48:break
                if len(added)==48:break
            cuts+=len(added)
            if not added:return 'R',models,cuts
        return '?',models,cuts

def up_conflict(form):
    occ=defaultdict(list);remaining=list(map(len,form));Q=deque()
    for i,c in enumerate(form):
        if not c:return True
        if len(c)==1:Q.append(c[0])
        for a in c:occ[a].append(i)
    val=set()
    while Q:
        a=Q.popleft()
        if -a in val:return True
        if a in val:continue
        val.add(a)
        for i in occ[-a]:
            remaining[i]-=1
            if remaining[i]==0:return True
            if remaining[i]==1:Q.append(next(l for l in form[i] if -l not in val))
    return False

def certify(form):
    with Solver(name='g4',bootstrap_with=form,with_proof=True) as s:
        assert s.solve() is False
        proof=s.get_proof() or []
    extra=[]
    with Solver(name='m22',bootstrap_with=form) as ck:
        for line in proof:
            if line.startswith('d'):continue
            a=list(map(int,line.split()))
            if not a:continue
            assert a.pop()==0
            if not a:break
            ok,_=ck.propagate(assumptions=[-l for l in a])
            if ok:return 'UNSAT, RUP step not verified',len(extra)
            extra.append(a);ck.add_clause(a)
    return ('RUP' if up_conflict(form+extra) else 'UNSAT, final UP not verified'),len(extra)

st=monotonic()
for ix,(e,t) in enumerate([(2,1),(3,7),(7,3),(7,7)]):
    P=Audit(seed(e,t))
    status,m,k=P.run(min(st+265,monotonic()+54))
    P.s.delete()
    cert=certify(P.f) if status=='U' else None
    h=sha256()
    for c in P.f:h.update((' '.join(map(str,c))+' 0\n').encode('ascii'))
    print((e,t),status,"models",m,"root challenge cuts",k,"clauses",len(P.f),
          "CNF body SHA256",h.hexdigest(),"certificate",cert,flush=True)
    del P
print("Elapsed",round(monotonic()-st,2))
```
