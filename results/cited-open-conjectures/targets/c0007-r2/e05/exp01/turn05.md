```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

# Test whether the saturated-211 exclusions even need a template, a degree
# bound, or K5 avoidance. Use just the ordinary outward sweep here: this
# independently audits the earlier result without assuming mixed sweeps.
start = monotonic()

class Search:
    def __init__(self,n):
        self.n=n
        self.V=range(1,n+1)
        self.p=IDPool()
        self.edges=list(combinations(self.V,2))
        self.B={ij:self.p.id() for ij in self.edges}
        self.F=self.p.id()
        self.C=[[-self.F]]
        self.slots={}
        self.saturation()
        self.peel()

    def OR(self,*v):
        v=tuple(dict.fromkeys(x for x in v if x!=self.F))
        if not v: return self.F
        if -self.F in v: return -self.F
        if len(v)==1: return v[0]
        z=self.p.id()
        self.C.append([-z,*v])
        self.C.extend([[z,-x] for x in v])
        return z

    def AND(self,*v): return -self.OR(*(-x for x in v))

    def sweep(self,A,col,descending):
        D={}
        for v in self.V:
            line=([(i,v) for i in range(1,v)] if col else
                  [(v,j) for j in range(v+1,self.n+1)])
            t=self.F
            for ij in (reversed(line) if descending else line):
                D[ij],t=t,self.OR(t,A[ij])
        return D

    def saturation(self):
        B=self.B
        pre=[dict.fromkeys(B,-self.F)]
        post=[None]*4+[dict.fromkeys(B,-self.F)]
        for k in range(4):
            pre.append(self.sweep({ij:self.AND(b,pre[k][ij]) for ij,b in B.items()},
                                  k%2==0,k%2==1))
        for k in reversed(range(4)):
            post[k]=self.sweep({ij:self.AND(b,post[k+1][ij]) for ij,b in B.items()},
                               k%2==0,k%2==0)
        # pre[2],post[2] are exactly the strict U and S tests. The other
        # four ways of positioning a cell detect all one-edge completions.
        for ij,b in B.items():
            W=[self.AND(pre[k][ij],post[k][ij]) for k in range(5)]
            self.C.append([-b,-W[2]])
            self.C.append([b,*W])

    def peel(self):
        A=self.B
        for r in range(1,5):
            H={}; D={}
            for ij in A: H.setdefault(ij[r%2],[]).append(ij)
            for v,ls in H.items():
                t=self.F
                for ij in sorted(ls,reverse=r%2==0):
                    if t!=self.F: D[ij]=self.AND(t,A[ij])
                    t=self.OR(t,A[ij])
                self.slots[r,v]=t
            A=D
        self.C.extend([[-x] for x in A.values()])
        assert len(self.slots)==4*self.n-10

    def am(self,X,k):
        if k<len(X):
            self.C.extend(CardEnc.atmost(X,bound=k,vpool=self.p).clauses)

    def degrees(self,deficit):
        ds=[]
        for i in self.V:
            X=[b for ij,b in self.B.items() if i in ij]
            E=[self.p.id() for _ in range(deficit)]
            Y=X+[-z for z in E]
            # deg_blue = 7 + sum(E).
            k=7+deficit
            self.am(Y,k); self.am([-y for y in Y],len(Y)-k)
            self.C.extend([[-b,a] for a,b in zip(E,E[1:])])
            ds+=E
        self.am(ds,deficit)

    def template(self,seq):
        M=Counter(seq+(16,17,18,19))
        Y={(i,t):self.p.id() for i in self.V for t in M}
        for i in self.V:
            X=[Y[i,t] for t in M]
            self.C.append(X); self.am(X,1)
        for t,k in M.items():
            X=[Y[i,t] for i in self.V]
            self.am(X,k); self.am([-x for x in X],self.n-k)
        J={(i,h):self.OR(*(Y[i,t] for t in M if t<16 and (t>>h)&1))
           for i in self.V for h in range(4)}
        for (i,j),b in self.B.items():
            for a,c in ((i,j),(j,i)):
                for h in range(4):
                    z=Y[a,16+h]; u=J[c,h]
                    self.C.extend([[-z,-u,b],[-z,u,-b]])
            for h in range(4):
                self.C.append([-Y[i,1<<h],-Y[j,1<<h],b])

    def audit(self,model):
        pos=set(model)
        R={ij for ij,b in self.B.items() if b not in pos}
        count=0; blocked=set()
        for a,b,c,d,e,f in combinations(self.V,6):
            red=R.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
            count+=not red
            if len(red)==1: blocked.update(red)
        assert not count and blocked==R
        K=sum(all(ij in R for ij in combinations(q,2)) for q in combinations(self.V,5))
        mask=sum(1<<j for j,ij in enumerate(self.edges) if ij in R)
        holes=[k for k,x in self.slots.items() if x not in pos]
        return hex(mask),len(R),K,count,holes

def certified(g,units,label,budget):
    # No assumption interface in proof generation: branch literals are CNF
    # units. Replay every nondeletion as RUP against the original CNF plus
    # verified additions. Ignoring deletion preserves soundness.
    cnf=g.C+[[u] for u in units]
    with Glucose4(bootstrap_with=cnf,with_proof=True) as s:
        s.conf_budget(budget)
        result=s.solve_limited()
        if result is None:
            print(label,'UNKNOWN',s.accum_stats()['conflicts'],flush=True)
            return result
        if result:
            obj=g.audit(s.get_model())
            print(label,'SAT: mask,red,K5,AP6,holes',obj,flush=True)
            if g.n==25 and obj[2]==0:
                raise SystemExit
            return result
        proof=s.get_proof() or []
    digest=sha256(); adds=0
    with Glucose4(bootstrap_with=cnf) as ck:
        for line in proof:
            if line.startswith('d'): continue
            ls=list(map(int,line.split()))
            assert ls[-1]==0
            clause=ls[:-1]
            assert not ck.propagate(assumptions=[-x for x in clause])[0],(label,adds,clause)
            ck.add_clause(clause)
            digest.update((line+'\n').encode())
            adds+=1
        assert not ck.propagate()[0],(label,'no verified terminal contradiction')
    print(label,'UNSAT; checked RUP additions',adds,'sha256',digest.hexdigest(),flush=True)
    return False

def templates():
    T=[]
    maps=[[sum((1<<q[i]) for i in range(4) if (m>>i)&1) for m in range(16)]
          for q in permutations(range(4))]
    heavy=[m for m in range(1,16) if m.bit_count()>1]
    for sz in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
        sing=tuple(1<<i for i in range(4) for _ in range(sz[i]))
        S=set()
        for h in combinations_with_replacement(heavy,21-len(sing)):
            if all(sum((m>>i)&1 for m in h)==7-sz[i] for i in range(4)):
                S.add(min(tuple(sorted(a[m] for m in sing+h)) for a in maps))
        T.extend(sorted(S))
    return T

# Small exact controls detect whether the asserted purity is already false
# at small n. No K5 constraints in these controls.
for n in (6,7,8,9,10,12):
    g=Search(n)
    neg=[-x for x in g.slots.values()]
    g.C.append(neg); g.am(neg,1)
    certified(g,[],('saturated','one-hole','n',n),3000)

T=templates()
g=Search(25)
neg=[-x for x in g.slots.values()]
g.C.append(neg); g.am(neg,1)
roundflags=[g.OR(*(-x for (rr,v),x in g.slots.items() if rr==r)) for r in range(1,5)]
openrounds=list(range(1,5))
for level in ['only-AP-and-saturation','plus-degrees','plus-K5']:
    if level=='plus-degrees': g.degrees(3)
    if level=='plus-K5':
        g.C.extend([[g.B[ij] for ij in combinations(q,2)] for q in combinations(g.V,5)])
    still=[]
    for r in openrounds:
        if certified(g,[roundflags[r-1]],(211,level,'outer hole round',r),14000) is not False:
            still.append(r)
    openrounds=still
    if not still: break

if openrounds:
    base=len(g.C)
    for t in (7,11,15):
        del g.C[base:]
        g.template(T[t])
        for r in openrounds:
            certified(g,[roundflags[r-1]],(211,'saturated',t,'outer hole round',r),30000)

# Saturation is mandatory at 210, without any extra hypothesis. Unlike the
# earlier 210 runs this enforces an actual AP6 witness through EVERY red cell.
g=Search(25)
g.C.extend([[x] for x in g.slots.values()])
g.degrees(5)
g.C.extend([[g.B[ij] for ij in combinations(q,2)] for q in combinations(g.V,5)])
base=len(g.C)
for t in (3,4,7,8,9,11,14,15):
    if monotonic()-start>265: break
    del g.C[base:]
    g.template(T[t])
    certified(g,[],(210,'saturated-full',t),85000)
print('elapsed',round(monotonic()-start,1),flush=True)
```
