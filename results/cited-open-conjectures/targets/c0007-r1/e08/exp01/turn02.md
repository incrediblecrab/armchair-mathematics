```python
from pathlib import Path
import sys
from itertools import combinations
from time import monotonic
from tempfile import gettempdir

w = Path(gettempdir()) / "ap6credits_0jn3q6lj"
sys.path.insert(0, str(w))
from credits import Instance, scan, direct

(w / "dual.py").write_text(r'''
from credits import Instance
from itertools import combinations

class Dual(Instance):
    def build(self):
        super().build()
        n = self.n
        self.dual = {}
        self.head, self.tail = {}, {}
        m, z = [-1]*n, [-1]*n
        for j in reversed(range(1,n)):
            h1 = h3 = -1
            for i in range(j):
                g = self.x[i,j]
                self.head[i,j] = (1,h1,m[i],h3,z[i])
                oldm = m[i]
                z[i] = self.OR(z[i],self.AND(g,h3))
                m[i] = self.OR(m[i],self.AND(g,h1))
                h1 = self.OR(h1,g)
                h3 = self.OR(h3,self.AND(g,oldm))

        # Inward witnesses. t1 means i has a blue edge to (i,j);
        # t2 means a larger row in this column has that witness;
        # t3 means an earlier column of this row has the t2 witness.
        t1s,t3s = [-1]*n,[-1]*n
        r3 = [-1]*n
        bad3 = [[] for _ in range(n)]
        for j in range(1,n):
            t2 = t4 = c2 = c4 = -1
            bad4 = []
            for i in reversed(range(j)):
                g = self.x[i,j]
                t1,t3 = t1s[i],t3s[i]
                T = (t4,t3,t2,t1,1)
                H = self.head[i,j]
                self.tail[i,j] = T
                for h,t in zip(H,T):
                    self.clause(-g,-h,-t)
                # Search inclusion-maximal blue avoiders only. If any
                # avoider exists, adding safe blue edges reaches one.
                self.clause(g,*(self.AND(h,t) for h,t in zip(H,T)))

                c2 = self.OR(c2,self.AND(g,t1,-t2))
                r3[i] = self.OR(r3[i],self.AND(g,t1,t2,-t3))
                c4 = self.OR(c4,self.AND(g,t1,t2,t3,-t4))
                bad3[i].append(self.AND(g,t2,-t1))
                bad4.append(self.AND(g,t3,-t4,self.OR(-t1,-t2)))

                if ("D",i) in self.slots:
                    # An earned D is necessarily the first blue edge
                    # in its row (scanning j upwards), and has h2,h3.
                    D = self.slots["D",i]
                    self.clause(-D,-g,t1,H[2])
                    self.clause(-D,-g,t1,H[3])
                t1s[i] = self.OR(t1,g)
                t3s[i] = self.OR(t3,self.AND(g,t2))
                t2 = self.OR(t2,self.AND(g,t1))
                t4 = self.OR(t4,self.AND(g,t3))
            if j>=2:
                self.dual["c2",j] = c2
            if j>=4:
                self.dual["c4",j] = c4
                for h in bad4:
                    self.clause(-h,-c4)
                for i in range(j):
                    g = self.x[i,j]
                    h1 = self.head[i,j][1]
                    t3 = self.tail[i,j][1]
                    self.clause(-c4,-g,h1,t3)
            else:
                assert c4==-1
        for i in range(n-1):
            self.dual["r1",i] = t1s[i]
        for i in range(n-3):
            self.dual["r3",i] = r3[i]
            for h in bad3[i]:
                self.clause(-h,-r3[i])
        assert len(self.dual) == len(self.slots)

    def budget(self,e):
        super().budget(e)
        d = len(self.dual)-e
        miss = [-v for v in self.dual.values()]
        if d:
            self.card(miss,d)
            self.card(miss,d,atleast=True)
        else:
            self.cnf.extend([-s] for s in miss)
''')

from dual import Dual
from pysat.solvers import Solver

# Independently verify the dual charging identity and the criterion
# for a red edge to be unaddable, including red edges on boundary rows.
small = Dual(6)
edges = list(combinations(range(6),2))
def ev(lit,vals):
    return vals[abs(lit)] == (lit>0)
gates = sorted((v,key) for key,v in small.cache.items())
maximal = {}
for k in range(1<<15):
    B = {p for b,p in enumerate(edges) if k>>b&1}
    if scan(6,B) is None:
        continue
    vals = {1:True, **{v:(p in B) for p,v in small.x.items()}}
    for v,key in gates:
        vals[v] = any(ev(l,vals) for l in key)
    assert sum(ev(v,vals) for v in small.dual.values()) == len(B)
    sat = True
    for p in set(edges)-B:
        unaddable = any(ev(h,vals) and ev(t,vals)
                        for h,t in zip(small.head[p],small.tail[p]))
        assert unaddable == (scan(6,B|{p}) is None)
        sat &= unaddable
    if sat:
        maximal[len(B)] = maximal.get(len(B),0)+1
        if direct(6,B)[0]==0:
            assert all(any(ev(l,vals) for l in c) for c in small.cnf)
print("six-vertex AP6-free maximal blue graphs by size:",maximal,flush=True)

# A fresh solver for each budget. No timeout or conflict cutoff is an exclusion.
I = Dual()
base, top = len(I.cnf), I.top
from threading import Timer
for budget,seconds in [(90,115),(89,55),(88,55)]:
    del I.cnf[base:]
    I.top = top
    I.budget(budget)
    print("budget",budget,"vars",I.top,"clauses",len(I.cnf),flush=True)
    with Solver(name="m22",bootstrap_with=I.cnf) as s:
        timer = Timer(seconds,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("budget",budget, {None:"UNKNOWN",False:"UNSAT, unchecked",True:"SAT"}[ans],
              s.accum_stats(),flush=True)
        if ans is True:
            pos = set(s.get_model())
            B = {p for p,v in I.x.items() if v in pos}
            counts = direct(25,B)
            assert counts==(0,0) and len(B)==budget
            print("red mask",hex(sum(1<<i for i,p in enumerate(combinations(range(25),2))
                                     if p not in B)),
                  "hits among 53130 five-sets and 177100 six-sets:",counts,flush=True)
            break
```
