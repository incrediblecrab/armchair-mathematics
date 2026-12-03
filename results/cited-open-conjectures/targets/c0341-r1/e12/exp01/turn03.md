```python
from pathlib import Path
import sys
work = Path("/tmp/nonagon_w8ow42cc")
sys.path.insert(0, str(work))
src = r'''
from core import *
from functools import lru_cache
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from itertools import combinations_with_replacement

@lru_cache(None)
def hostmis(m):
    if not m: return 0
    u=max(bits(m), key=lambda i:(A[i]&m).bit_count())
    b=1<<u
    return max(hostmis(m^b),1+hostmis(m&~(A[u]|b)))

class Exact:
    def __init__(self,a,budget,solver="cadical195"):
        self.s=Solver(name=solver)
        self.pool=IDPool(start_from=109)
        self.a=a
        self.budget=budget
        self.satcalls=0
        self.stretch={}
        # L[e,h]: edge is present with length at most 1+2h.
        L={}
        for j in range(len(E)):
            for h in range(3):
                if h>=budget:
                    L[j,h]=j+1
                    continue
                z=self.pool.id()
                t=self.pool.id()
                self.stretch[j,h]=t
                # z = retained AND NOT(t); t means s_e >= h+1.
                self.s.add_clause([-t,j+1])
                self.s.add_clause([-z,j+1])
                self.s.add_clause([-z,-t])
                self.s.add_clause([-(j+1),t,z])
                if h: self.s.add_clause([-t,self.stretch[j,h-1]])
                L[j,h]=z
        if self.stretch:
            cnf=CardEnc.atmost(list(self.stretch.values()),bound=budget,
                               vpool=self.pool,encoding=EncType.seqcounter)
            self.s.append_formula(cnf.clauses)
        for l,cs in C.items():
            B=(7-l)//2
            for c in cs:
                if budget<=B:
                    self.s.add_clause([-1-j for j in c])
                else:
                    for inds in combinations_with_replacement(range(l),B):
                        self.s.add_clause([-L[j,inds.count(i)] for i,j in enumerate(c)])
        self.gates={}
        self.build_alpha()

    def gate(self,es):
        # True iff all listed edges are absent.
        if not es: return True
        if len(es)==1: return -(es[0]+1)
        if es not in self.gates:
            z=self.pool.id()
            self.gates[es]=z
            self.s.add_clause([z]+[j+1 for j in es])
            for j in es: self.s.add_clause([-z,-(j+1)])
        return self.gates[es]

    def clause(self,*lits):
        if any(x is True for x in lits): return
        self.s.add_clause([x for x in lits if x is not False])
    @staticmethod
    def neg(x): return (not x) if isinstance(x,bool) else -x

    def build_alpha(self):
        # f_i(S) is the maximum size in the processed prefix, forbidding
        # retained neighbors of S. No assumption that S itself is independent.
        order=[v(r,i) for i in range(9) for r in (0,2,3,1)]+[36,37]
        old={0:(0,0,[])}
        U=F=0
        def ge(row,k):
            lo,hi,z=row
            if k<=lo: return True
            if k>hi: return False
            return z[k-lo-1]
        for u in order:
            U|=1<<u
            F0=F
            F=(F|A[u])&~U
            fs=list(bits(F))
            ms=[0]
            for j in fs: ms += [m|(1<<j) for m in ms]
            new={}
            for m in ms:
                left=old[m&F0]
                right=old[(m|(1<<u))&F0]
                es=tuple(eid[min(u,j),max(u,j)] for j in bits(A[u]&m))
                lo=max(left[0],right[0]+1 if not es else 0)
                # Independent vertices in the not-yet-processed graph on
                # S plus the outside of the frontier can extend the prefix.
                hi=min(U.bit_count(),self.a-hostmis((ALL&~(U|F))|m))
                if hi<lo:
                    self.s.add_clause([])
                    return
                z=[self.pool.id() for k in range(lo+1,hi+1)]
                row=(lo,hi,z)
                new[m]=row
                g=self.gate(es)
                for k in range(lo+1, hi+2):
                    self.clause(self.neg(ge(left,k)),ge(row,k))
                    self.clause(self.neg(g),self.neg(ge(right,k-1)),ge(row,k))
                for x,y in zip(z,z[1:]): self.s.add_clause([-y,x])
                # Emptying one boundary bit can only increase the optimum.
                for j in bits(m):
                    sup=new[m^(1<<j)]
                    for k in range(max(sup[0]+1,lo),hi+1):
                        self.clause(self.neg(ge(row,k)),ge(sup,k))
            old=new
    def run(self,sec):
        t=time.monotonic()
        while time.monotonic()-t < sec:
            self.s.conf_budget(3000)
            res=self.s.solve_limited()
            self.satcalls+=1
            if res is not None: return res
        return None

def test(a,R,sec):
    inst=Exact(a,R)
    print("built",a,R,"vars",inst.pool.top,"clauses",inst.s.nof_clauses(),flush=True)
    res=inst.run(sec)
    print("result",a,R,res,"conflicts",inst.s.accum_stats()["conflicts"],flush=True)
    if res is True:
        M=set(inst.s.get_model())
        keep=[j for j in range(108) if j+1 in M]
        lens={j:1+2*sum(t in M for (i,h),t in inst.stretch.items() if i==j)
              for j in keep}
        assert not witnesses(keep,a+1,1,random.Random(1))
        assert all(any(e not in lens for e in c) or sum(lens[e] for e in c)>=9
                   for cs in C.values() for c in cs)
        print("candidate (edge, length)",[(E[j],lens[j]) for j in keep],flush=True)
    inst.s.delete()
'''
(work/"exact.py").write_text(src)
from exact import test
for a in (16,15,14,13):
    test(a,113-7*a,42)
```
