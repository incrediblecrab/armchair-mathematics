```python
from pathlib import Path
from tempfile import mkdtemp
import sys
work = Path(mkdtemp(prefix="singleton_glue_"))
(work / "seed.py").write_text(r'''
from itertools import combinations, product
from math import gcd
from collections import defaultdict, Counter
from pysat.solvers import Solver

def prim(v):
    g=gcd(*v)
    if not g: return (0,0,0)
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)

def cross(a,b):
    x,y,z=a; u,v,w=b
    return (y*w-z*v,z*u-x*w,x*v-y*u)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def box(n):
    return sorted({prim(v) for v in product(range(-n,n+1),repeat=3) if any(v)})

def flats(P):
    F=defaultdict(set)
    for i,j in combinations(range(len(P)),2):
        F[prim(cross(P[i],P[j]))].update((i,j))
    return {v:tuple(sorted(f)) for v,f in F.items()}

class Search:
    def __init__(self,P,F,h,core=True):
        self.P,self.h=P,h
        n=len(P)
        self.nv=2*n
        self.cnf=[]
        self.private=[i for i in range(n) if i!=h]
        self.r=[i+1 for i in range(n)]
        self.b=[n+i+1 for i in range(n)]
        r,b=self.r,self.b
        add=self.cnf.append
        add([-r[h]]); add([-b[h]])
        add([r[i] for i in self.private]); add([b[i] for i in self.private])
        for i in self.private: add([-r[i],-b[i]])
        wr=defaultdict(list); wb=defaultdict(list)
        for f in F.values():
            if h in f:
                for i,j in combinations((i for i in f if i!=h),2):
                    add([-r[i],-b[j]]); add([-b[i],-r[j]])
            elif len(f)==2:
                i,j=f
                add([-r[i],-r[j]]); add([-b[i],-b[j]])
            else:
                flags=[]
                for c,o,w in [(r,b,wb),(b,r,wr)]:
                    a=self.var(); flags.append(a)
                    for i,j in combinations(f,2): add([-c[i],-c[j],a])
                    add([-a]+[o[i] for i in f])
                    for j in f:
                        add([-a]+[c[i] for i in f if i!=j])
                        w[j].append(a)
                add([-flags[0],-flags[1]])
        self.safe=[]
        for c,w in [(r,wr),(b,wb)]:
            for i in self.private:
                if core: add([-c[i]]+w[i])
                else:
                    s=self.var()
                    self.safe.append(s)
                    add([-c[i],s]+w[i])
    def var(self):
        self.nv+=1
        return self.nv
    def cardinal(self,lits,bound,kind):
        from pysat.card import CardEnc,EncType
        f=getattr(CardEnc,kind)(lits=lits,bound=bound,top_id=self.nv,encoding=EncType.seqcounter)
        self.cnf.extend(f.clauses); self.nv=max(self.nv,f.nv)
    def read(self,model):
        pos={x for x in model if x>0}
        return [[self.P[i] for i in self.private if c[i] in pos] for c in (self.r,self.b)]
''')
sys.path.insert(0,str(work))
from seed import *
from time import monotonic
start=monotonic()
print("work",work,flush=True)
for height in (2,3):
    P=box(height); F=flats(P)
    reps=[v for v in P if v[0]>=v[1]>=v[2]>=0]
    print("height",height,"points",len(P),"flats",sorted(Counter(map(len,F.values())).items()),flush=True)
    for h in reps:
        if monotonic()-start>215: break
        q=Search(P,F,P.index(h))
        with Solver(name='g4',bootstrap_with=q.cnf) as s:
            s.conf_budget(18000)
            res=s.solve_limited()
            print(h,{False:"UNSAT",True:"SAT",None:"budget"}[res],
                  "conflicts",s.accum_stats()["conflicts"],flush=True)
            if res: print("all-private-unsafe seed",q.read(s.get_model()),flush=True)
```

