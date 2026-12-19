```python
from itertools import combinations
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4
from time import monotonic

# Ordered positions are 1-based. Positive edge literals mean BLUE.
# The same solver can be reused for different hole assumptions.
class Instance:
    def __init__(self,n=25):
        self.n=n
        self.p=IDPool()
        self.C=[]
        self.V=tuple(range(1,n+1))
        self.E={ij:self.p.id(('blue',ij)) for ij in combinations(self.V,2)}
        self.peels={}
        self.templates={}
    def gate(self,op,xs):
        xs=list(xs)
        if len(xs)==1: return xs[0]
        v=self.p.id()
        if op=='or':
            self.C.append([-v]+xs)
            self.C.extend([[v,-x] for x in xs])
        else:
            self.C.append([v]+[-x for x in xs])
            self.C.extend([[-v,x] for x in xs])
        return v
    def card(self,xs,lo,hi):
        xs=list(xs)
        for method,b,needed in [(CardEnc.atleast,lo,lo>0),(CardEnc.atmost,hi,hi<len(xs))]:
            if needed:
                self.C.extend(method(lits=xs,bound=b,vpool=self.p,encoding=EncType.seqcounter).clauses)
    def exact_path(self):
        # U[b,e] = exists f>e with bf blue and an earlier blue af, a<b.
        # S[b,e] = exists c>b with ce blue and a shorter blue cd, c<d<e.
        E=self.E
        left={}; shorter={}
        for j in self.V:
            prev=self.gate('or',[])
            for i in range(1,j):
                left[i,j]=prev
                prev=self.gate('or',[prev,E[i,j]])
        for i in self.V:
            prev=self.gate('or',[])
            for j in range(i+1,self.n+1):
                shorter[i,j]=prev
                prev=self.gate('or',[prev,E[i,j]])
        U={}; S={}
        for i in self.V:
            prev=self.gate('or',[])
            for j in range(self.n,i,-1):
                U[i,j]=prev
                prev=self.gate('or',[prev,self.gate('and',[left[i,j],E[i,j]])])
        for j in self.V:
            prev=self.gate('or',[])
            for i in range(j-1,0,-1):
                S[i,j]=prev
                prev=self.gate('or',[prev,self.gate('and',[shorter[i,j],E[i,j]])])
        for ij in E: self.C.append([-E[ij],-U[ij],-S[ij]])
    def peel(self,inside=False):
        # Outward-end peeling sweeps leftmost in column, rightmost in row.
        # Independent check: inward-end peeling sweeps shortest in row,
        # shortest in column. Each inward sweep increases the minimum gap.
        alive=self.E.copy(); slots={}
        for r in range(1,5):
            bycol=(r%2==1) != inside
            groups={}
            for i,j in alive: groups.setdefault(j if bycol else i,[]).append((i,j))
            nxt={}
            for v,ijs in sorted(groups.items()):
                seq=sorted(ijs,reverse=(bycol==inside))
                prev=None
                for ij in seq:
                    if prev is not None:
                        nxt[ij]=self.gate('and',[prev,alive[ij]])
                        prev=self.gate('or',[prev,alive[ij]])
                    else: prev=alive[ij]
                slots[r,v]=prev
            alive=nxt
        self.C.extend([[-x] for x in alive.values()])
        assert Counter(r for r,v in slots)=={r:self.n-r for r in range(1,5)}
        self.peels[inside]=slots
    def base(self):
        self.exact_path()
        self.peel()
        self.peel(True)
        for i in self.V:
            self.card([x for ij,x in self.E.items() if i in ij],7,10)
    def template(self,s):
        # 16+i is root i (i=0..3); t=1..15 is an outsider's blue mask.
        ms=[int(c,16) for c in s]
        assert len(ms)==21 and sum(m.bit_count() for m in ms)==28
        mult=Counter(ms+[16,17,18,19])
        T=list(sorted(mult))
        Y={(i,t):self.p.id() for i in self.V for t in T}
        start=len(self.C)
        for i in self.V:
            self.card([Y[i,t] for t in T],1,1)
        for t in T: self.card([Y[i,t] for i in self.V],mult[t],mult[t])
        for (i,j),x in self.E.items():
            for a in T:
                for b in T:
                    if a>=16 and b>=16: sign=-1
                    elif max(a,b)>=16: sign=1 if min(a,b)&(1<<(max(a,b)-16)) else -1
                    elif a==b and a.bit_count()==1: sign=1
                    else: continue
                    self.C.append([-Y[i,a],-Y[j,b],sign*x])
        switch=self.p.id()
        for k in range(start,len(self.C)): self.C[k].append(-switch)
        self.templates[s]=switch
    def holes(self,key):
        return [v if k!=key else -v for k,v in self.peels[False].items()]
    def check(self,model):
        pos=set(x for x in model if x>0)
        blue={ij for ij,x in self.E.items() if x in pos}
        redmask=sum(1<<k for k,ij in enumerate(self.E) if ij not in blue)
        ks=[q for q in combinations(self.V,5) if all(ij not in blue for ij in combinations(q,2))]
        aps=sum(all(ij in blue for ij in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in combinations(self.V,6))
        return redmask,ks,aps

ss={7:'111122223444458889ace',11:'11112222344445889aacc',15:'111122223444568889acc'}
g=Instance()
g.base()
# Both sweeps consume every edge: 89 blue forces at most one inward vacancy.
g.card(list(g.peels[True].values()),89,90)
for s in ss.values(): g.template(s)
# Every five-set needs at least one blue pair.
g.C.extend([[g.E[p] for p in combinations(q,2)] for q in combinations(g.V,5)])
print("variables, clauses:",g.p.top,len(g.C),flush=True)
start=monotonic()
for t,s in ss.items():
    with Glucose4(bootstrap_with=g.C) as sol:
        counts=Counter(); closed=[]; costs=[]
        keys=list(g.peels[False])
        # Include the easiest boundary branches and sample every round first.
        keys.sort(key=lambda k:(min(k[1]-1,25-k[1]),k[0],-k[1]))
        for key in keys:
            ass=g.holes(key)+[g.templates[s]]+[-z for h,z in g.templates.items() if h!=s]
            sol.conf_budget(180)
            ans=sol.solve_limited(assumptions=ass)
            counts[str(ans)]+=1
            if ans is False: closed.append(key)
            if ans is True:
                m,ks,aps=g.check(sol.get_model())
                print("MODEL",t,key,hex(m),m.bit_count(),len(ks),aps,flush=True)
                assert m.bit_count()==211 and not ks and aps==0
                break
            if monotonic()-start>(list(ss).index(t)+1)*77: break
        print("template",t,"statuses",dict(counts),"UNSAT hole keys",closed,
              "conflicts",sol.accum_stats()['conflicts'],"elapsed",round(monotonic()-start,1),flush=True)
```
