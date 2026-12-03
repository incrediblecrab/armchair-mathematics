```python
from itertools import combinations as choose, combinations_with_replacement as cwr, product, permutations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def bits(m):
    while m:
        h=m&-m
        yield h.bit_length()-1
        m^=h

def seed(e,t):
    E=[(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),(3,4),(3,5),(3,6),(3,7)]
    E += [p for h,p in enumerate(((5,6),(5,7),(6,7))) if e>>h&1]
    if t is not None:
        E += [(0,8),(3,8)]+[(j,8) for h,j in enumerate((4,6,7)) if t>>h&1]
    A=[0]*(8+(t is not None))
    for a,b in E:A[a]|=1<<b;A[b]|=1<<a
    return tuple(A)

def code(A,S):
    return sum((A[i]>>j&1)<<h for h,(i,j) in enumerate(choose(S,2)))

one,two,p6={},{},set()
for p in permutations(range(6)):
    A=[0]*6
    for i,j in zip(p,p[1:]):A[i]|=1<<j;A[j]|=1<<i
    p6.add(code(A,range(6)))
    one.setdefault(code(A,range(5)),set()).add(A[5]&31)
    two.setdefault((code(A,range(4)),A[4]&15,A[4]>>5&1),set()).add(A[5]&15)
assert len(p6)==360

@lru_cache(None)
def projections(n,S):
    g=[0]*(1<<len(S)); idx=[]
    for t in range(1<<n):
        k=sum((t>>j&1)<<h for h,j in enumerate(S))
        g[k]|=1<<t;idx.append(k)
    return g,idx

class Cert:
    def __init__(self,A):
        n=len(A);self.pool=p=IDPool();assert p.id()==1
        form=self.form=[[1]];self.on={}
        self.gates={}
        def switch(k):
            if k not in self.on:self.on[k]=p.id()
            return self.on[k]
        def cap(ls,k,*guards):
            if len(ls)<=k:return
            f=CardEnc.atmost(ls,bound=k,vpool=p).clauses if k>=0 else [[]]
            form.extend([-g for g in guards]+c for c in f)
        named=(1<<n)-1;valid=(1<<(1<<n))-2
        for S in choose(range(n),5):
            g,_=projections(n,S)
            for k in one.get(code(A,S),()):valid&=~g[k]
        def role(t):
            return 'O' if not t&8 else 'Y' if t&1 else 'J' if t&2 else 'B' if t&4 else 'U'
        T=[t for t in bits(valid) if role(t)!='U' or t&48==48]
        V=[1]*n+[p.id() for _ in T]
        N=len(V)
        bad=[[0]*(1<<n) for _ in range(2)]
        for S in choose(range(n),4):
            g,idx=projections(n,S);c=code(A,S)
            for edge in (0,1):
                blocks=[sum(g[h] for h in two.get((c,k,edge),())) for k in range(16)]
                for t in T:bad[edge][t]|=blocks[idx[t]]
        C=[a|1<<j for j,a in enumerate(A)]
        ad=[C[j]|sum(1<<q for q,t in enumerate(T,n) if t>>j&1) for j in range(n)]
        terminal=set()
        for z,t in enumerate(T,n):
            if role(t)=='O' or bad[1][t]&1==0:terminal.add(z)
            canmove=t|1<<z; forced=[]
            for q,u in enumerate(T,n):
                if z==q:continue
                may0=not(bad[0][t]>>u&1) and {role(t),role(u)}!={'B','U'}
                may1=not(bad[1][t]>>u&1)
                if may1:
                    canmove|=1<<q
                    if not may0:forced.append(V[q])
                elif not may0 and z<q:
                    form.append([-switch("pair"),-V[z],-V[q]])
            ad.append(canmove)
            cap(forced,11-t.bit_count(),switch("trdeg"),V[z])
        for z,a in enumerate(A):
            cap([V[q] for q,t in enumerate(T,n) if t>>z&1],11-a.bit_count(),
                switch("deg"+str(z)))
        Ds=list(cwr(range(n),3))
        safe={D:((1<<N)-1)&~(ad[D[0]]|ad[D[1]]|ad[D[2]]) for D in Ds}
        moves={D:sorted({tuple(sorted(f)) for f in product(*(bits(C[c]) for c in D))}) for D in Ds}
        roots=[((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7)]
        if n==9:roots.append(((1,2,5),8))

        @lru_cache(None)
        def oneleft(D,z):
            if z in terminal:return V[z]
            needed=set()
            for F in moves[D]:
                mask=ad[z]&safe[F]
                if not mask:return -1
                if not mask&named:needed.add(mask)
            # If one reply set contains another, the smaller suffices.
            minimal=[]
            for mask in sorted(needed,key=lambda m:(m.bit_count(),m)):
                if not any(prev&mask==prev for prev in minimal):minimal.append(mask)
            return self.gate([V[z]]+[self.gate([V[q] for q in bits(mask)],False)
                                      for mask in minimal],True)
        for k,(D,z) in enumerate(roots):
            root=switch("root"+str(k))
            for F in moves[D]:
                opts=self.gate((oneleft(F,q) for q in bits(ad[z]&safe[F])),False)
                if opts!=1:form.append([-root,opts])
        self.nt=len(T)

    def gate(self,ls,and_gate):
        a,b=(1,-1) if and_gate else (-1,1)
        vals=frozenset(ls)-{a}
        if b in vals:return b
        if not vals:return a
        if len(vals)==1:return next(iter(vals))
        key=and_gate,vals
        if key not in self.gates:
            h=self.pool.id();self.gates[key]=h
            if and_gate:self.form.extend([[-h,v] for v in sorted(vals)])
            else:self.form.append([-h]+sorted(vals))
        return self.gates[key]

    def minimize(self):
        names=list(self.on)
        with Solver(name='g4',bootstrap_with=self.form) as s:
            def sat(keys):return s.solve(assumptions=[self.on[k] for k in keys])
            assert not sat(names)
            # Test expensive constraints first. Root indices 0..4 are in
            # displayed order; degree indices are vertex labels.
            for k in ['trdeg','pair']+['deg'+str(i) for i in range(9)]+['root'+str(i) for i in range(5)]:
                if k not in names:continue
                trial=[q for q in names if q!=k]
                if not sat(trial):names=trial
            assert not sat(names)
            assert all(sat([q for q in names if q!=k]) for k in names)
        return names

st=monotonic()
cases=[(e,t) for e in range(8) for t in (range(8) if e&2 else [None])
       if not any(code(seed(e,t),S) in p6 for S in choose(range(len(seed(e,t))),6))]
assert len(cases)==14
print("Inclusion-minimal groups sufficient for two-horizon exclusion; other switches are free.")
for e,t in cases:
    P=Cert(seed(e,t));core=P.minimize()
    print((e,t),"trace types",P.nt,"core",','.join(core),flush=True)
print("elapsed",round(monotonic()-st,2))
```
