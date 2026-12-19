```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def build(n,k,cap=None):
    v=IDPool()
    V=range(n)
    E=list(combinations(V,2))
    x={e:v.id(('r',e)) for e in E}
    F=[[-x[e] for e in combinations(S,2)] for S in combinations(V,k)]
    live={e:-x[e] for e in E}
    misses=[]
    for t in range(4):
        nxt={}
        groups={}
        for i,j in live:
            groups.setdefault(j if t%2==0 else i,[]).append((i,j))
        for g,seq in groups.items():
            if t%2: seq.reverse()
            p=None
            for e in seq:
                z=live[e]
                if p is None: p=z; continue
                q=v.id(); a=v.id()
                F.extend([[-p,q],[-z,q],[p,z,-q],
                          [p,-a],[z,-a],[-p,-z,a]])
                nxt[e]=a
                p=q
            misses.append(-p)
        live=nxt
    F.extend([[-lit] for lit in live.values()])
    if cap is not None:
        D=[]
        for i in V:
            inc=[x[e] for e in E if i in e]
            # The additional positive inputs can record unused degree capacity.
            full=CardEnc.atmost(inc,cap,vpool=v,encoding=EncType.totalizer)
            F+=full.clauses
        slack=n*cap-2*(len(E)-len(misses))
        if slack<0: F.append([])
        else: F+=CardEnc.atmost(misses,slack//2,vpool=v,encoding=EncType.seqcounter).clauses
    return E,x,F

def mask(E,x,m):
    m=set(m)
    return sum(1<<i for i,e in enumerate(E) if x[e] in m)
def counts(n,k,E,M):
    r={e for i,e in enumerate(E) if (M>>i)&1}
    return (sum(all(e in r for e in combinations(s,2)) for s in combinations(range(n),k)),
            sum(not any(e in r for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in combinations(range(n),6)))

E,x,F=build(12,3)
A=[]
with Solver(name='cadical195',bootstrap_with=F) as s:
    while s.solve():
        M=mask(E,x,s.get_model()); A.append(M)
        s.add_clause([(-x[e] if M>>i&1 else x[e]) for i,e in enumerate(E)])
print('12 actual number:',len(A),'minimal/maximal masks:',
      sum(not any(b!=a and (a&b)==b for b in A) for a in A),
      sum(not any(b!=a and (a&b)==a for b in A) for a in A))
print('12 marginal counts',[(e,sum(m>>i&1 for m in A)) for i,e in enumerate(E)],flush=True)

for n,k,cap,budget in [(18,4,12,800000),(19,4,12,1200000),(25,5,17,900000)]:
    E,x,F=build(n,k,cap)
    s=Solver(name='cadical195',bootstrap_with=F)
    t0=monotonic()
    for j in range(3 if n==18 else 1):
        s.conf_budget(budget)
        ok=s.solve_limited()
        print('n,cap,status,seconds',n,cap,ok,round(monotonic()-t0,2),flush=True)
        if not ok: break
        M=mask(E,x,s.get_model())
        print('mask,counts',hex(M),counts(n,k,E,M),flush=True)
        s.add_clause([(-x[e] if M>>i&1 else x[e]) for i,e in enumerate(E)])
    s.delete()
```
