```python
from pathlib import Path
import sys
work = Path("/tmp/g14-cuts-ydrrecug")
sys.path.insert(0,str(work))
from g14 import *
sat_src = r'''
from itertools import combinations
from functools import lru_cache
from pysat.solvers import Minisat22, Glucose4

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

class Oracle:
    def __init__(self,n,faces,solver=Minisat22):
        self.n=n
        self.faces=faces
        self.top=4*n
        self.s=solver()
        self.stars={}
        self.rain=[]
        for v in range(n):
            xs=[self.x(v,i) for i in range(4)]
            self.s.add_clause(xs)
            for x,y in combinations(xs,2):
                self.s.add_clause([-x,-y])
        # Every orbit of unrestricted maps has a representative in this domain.
        for v in range(min(n,3)):
            for i in range(v+1,4):
                self.s.add_clause([-self.x(v,i)])
        for f in faces:
            t=self.fresh()
            self.rain.append(t)
            for v,w in combinations(f,2):
                for i in range(4):
                    self.s.add_clause([-t,-self.x(v,i),-self.x(w,i)])
    def fresh(self):
        self.top+=1
        return self.top
    def x(self,v,i):
        return 4*v+i+1
    def star(self,nb):
        if nb not in self.stars:
            t=self.fresh()
            self.stars[nb]=t
            k=min(3,nb.bit_count())
            if k>=2:
                for bad in combinations(range(4),k-1):
                    self.s.add_clause([-t]+[self.x(u,i) for u in bits(nb)
                                            for i in range(4) if i not in bad])
        return self.stars[nb]
    def solve(self,nb,faces,stars):
        ass=[self.rain[f] for f in bits(faces)]
        ass.extend(self.star(nb[v]) for v in bits(stars) if nb[v].bit_count()>1)
        if not self.s.solve(assumptions=ass):
            return None
        m=self.s.get_model()
        return tuple(next(i for i in range(4) if m[self.x(v,i)-1]>0)
                     for v in range(self.n))

def profile(c,nb,faces,eligible):
    d=sum(1<<v for v,s in enumerate(nb)
          if len({c[u] for u in bits(s)}) < min(3,s.bit_count()))
    r=sum(1<<i for i in bits(eligible) if len({c[u] for u in faces[i]})<3)
    return d,r

def direct_check(nb,faces,mask):
    adj=nb[:]
    for f in bits(mask):
        j=len(adj)
        adj.append(sum(1<<u for u in faces[f]))
        for u in faces[f]:
            adj[u]|=1<<j
    # Fresh final graph, no selectors, face assumptions, or symmetry breaking.
    n=len(adj)
    with Glucose4() as s:
        for v,ne in enumerate(adj):
            xs=[4*v+i+1 for i in range(4)]
            s.add_clause(xs)
            for x,y in combinations(xs,2):
                s.add_clause([-x,-y])
            t=min(3,ne.bit_count())
            if t:
                for q in combinations(range(4),t-1):
                    s.add_clause([4*u+i+1 for u in bits(ne) for i in range(4) if i not in q])
        return s.solve()

@lru_cache(None)
def tables(h):
    total=1<<h
    all_masks=(1<<total)-1
    inc=[]
    for i in range(h):
        half=1<<i
        inc.append((all_masks//((1<<(2*half))-1))*(((1<<half)-1)<<half))
    return all_masks,inc

def resolve(oracle,nb,eligible,first=None):
    n=len(nb)
    allv=(1<<n)-1
    c=first if first is not None else oracle.solve(nb,eligible,allv)
    if c is not None:
        assert profile(c,nb,oracle.faces,eligible)==(0,0)
        return 1, None, c
    ff=list(bits(eligible))
    all_masks,inc=tables(len(ff))
    fc=[sum(1<<v for v in oracle.faces[i]) for i in ff]
    hits=[0]*n
    for j,f in enumerate(fc):
        for v in bits(f):
            hits[v]|=inc[j]
    left=all_masks
    rounds=0
    while left:
        idx=left.bit_length()-1
        mark=cov=0
        for j in bits(idx):
            mark|=1<<ff[j]
            cov|=fc[j]
        c=oracle.solve(nb,mark,allv^cov)
        if c is None:
            assert not direct_check(nb,oracle.faces,mark)
            return rounds,mark,None
        d,r=profile(c,nb,oracle.faces,eligible)
        ok=all_masks
        for j,i in enumerate(ff):
            if (r>>i)&1:
                ok &= ~inc[j]
        for v in bits(d):
            ok &=hits[v]
        assert ok>>idx&1
        left &= ~ok
        rounds+=1
    return rounds,None,None
'''
(work/"cut_sat.py").write_text(sat_src)
from cut_sat import Oracle, resolve, profile
miss=array("Q")
with (work/"miss.bin").open("rb") as f:
    miss.frombytes(f.read())
assert len(miss)==len(set(miss))
oracle=Oracle(14,F)
hist=Counter()
tight=None
for idx,cut in enumerate(miss):
    if idx and idx%4000==0:
        oracle.s.delete()
        oracle=Oracle(14,F)
    nb=N[:]
    merged=0
    for j in bits(cut):
        u,v=E[j]
        nb[u]^=1<<v
        nb[v]^=1<<u
        merged|=I[j]
    elig=A&~merged
    rounds,zero,c=resolve(oracle,nb,elig)
    if zero is not None:
        print("INDEPENDENT ZERO", [E[j] for j in bits(cut)], [F[i] for i in bits(zero)])
        break
    hist[bool(c),rounds,"cuts"]+=1
    hist[bool(c),rounds,"masks"]+=1<<elig.bit_count()
    if tight is None or (not bool(c),rounds) > tight[0]:
        tight=((not bool(c),rounds),[E[j] for j in bits(cut)],
               [tuple(bits(nb[v])) for v in K], [F[i] for i in bits(elig)], c)
else:
    print("G14 residual complete", len(miss))
print("universal/rounds : cuts, guard masks",
      [(a,b,hist[a,b,"cuts"],hist[a,b,"masks"])
       for a,b in sorted({(x,y) for x,y,_ in hist})])
print("tight case",tight)
```
