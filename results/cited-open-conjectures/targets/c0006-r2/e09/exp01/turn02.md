```python
from pathlib import Path
import sys, time
work = Path("/tmp/mc4-ap9-two-rows-mvkypzrw")
sys.path.insert(0,str(work))
(work/"strength.py").write_text(r'''
from experiment import *
from pysat.card import CardEnc, EncType

def used(a,b,verts,m,right):
    lo,hi = verts.start,verts.stop-1
    if not lo<=a<b<=hi:
        return False
    order = [m-i//2 if (i%2==0)==right else 1+i//2 for i in range(m)]
    for x,y in zip(order,order[1:]):
        x,y = sorted((x,y))
        if a-lo>=x-1 and b-a>=y-x and hi-b>=m-y:
            return True
    return False

class Strong(Encoding):
    def __init__(self):
        super().__init__()
        self.inert = []
        for a,b in pairs:
            if not (used(a,b,V,9,False) or used(a,b,S,6,True)
                    or used(a,b,S,8,True) or (a==2 and b>=8)):
                self.inert.append((a,b))
                self.add(-E[a,b])
        # Each red edge is oriented using its diagonal bit. In the cyclic
        # order after v, common red neighbours before w and after w cannot
        # coexist. The two directions at v therefore give two blue cliques.
        self.arc = {}
        for (a,b),e in E.items():
            q = self.diag[a,b]
            for x,y,lit in ((a,b,-q),(b,a,q)):
                d = self.arc[x,y] = self.fresh()
                self.add(-d,e)
                self.add(-d,lit)
                self.add(-e,-lit,d)
            self.add(-e,self.arc[a,b],self.arc[b,a])
            self.add(-self.arc[a,b],-self.arc[b,a])
        for a,b,c in combinations(V,3):
            for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
                e = E[tuple(sorted((y,z)))]
                self.add(-self.arc[x,y],-self.arc[x,z],-e)
                self.add(-self.arc[y,x],-self.arc[z,x],-e)
        for v in V:
            for ls in ([self.arc[v,w] for w in V if w!=v],
                       [self.arc[w,v] for w in V if w!=v]):
                f = CardEnc.atmost(ls,8,top_id=self.n,encoding=EncType.totalizer)
                self.n = f.nv
                self.cnf.extend(f.clauses)

    def branch(self,p):
        base = super().branch(p)
        n = len(self.cnf)
        for j in S:
            h6,h8 = self.h6[j],self.h8[j]
            if p is None or j<=p:
                self.add(-E[1,j],h8)
                if j!=p:
                    self.add(-E[2,j],h6)
            else:
                # A non-H8 vertex beyond p need not be red to both rows.
                self.add(-E[1,j],-E[2,j],h8)
        out = self.cnf[n:]
        del self.cnf[n:]
        return base+out
''')
from strength import Strong, Solver, verify
f = Strong()
print("vars/common clauses/inert edges",f.n,len(f.cnf),len(f.inert),flush=True)
print("inert",f.inert,flush=True)
order = [8,None,28,9,27,10,26,11,25,12,24,13,23,14,22,15,21,16,20,17,19,18]
start = time.monotonic()
for p in order:
    with Solver(name="mcb",bootstrap_with=f.cnf+f.branch(p)) as s:
        s.conf_budget(65000)
        t = time.monotonic()
        result = s.solve_limited()
        print(p, {None:"UNKNOWN",False:"UNSAT",True:"SAT"}[result],
              s.accum_stats()["conflicts"],round(time.monotonic()-t,2),flush=True)
        if result is True:
            verify(s.get_model(),p)
            break
    if time.monotonic()-start>235:
        break
```
