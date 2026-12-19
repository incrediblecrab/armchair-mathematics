```python
import os, tempfile, time
work = tempfile.mkdtemp(prefix="e8nice-")
module = r'''
import json
from itertools import combinations
from pysat.solvers import Solver
from time import monotonic

with open("/tmp/e8rank4-s4p1x447.json") as f:
    hosts = json.load(f)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def contraction(h,e):
    pts = [m for m in h["lines"] if m >> e & 1]
    planes = [p for p in h["planes"] if p >> e & 1]
    lines = [sum(1<<j for j,m in enumerate(pts) if p&m == m) for p in planes]
    assert len(set(lines)) == len(lines)
    assert sum(m.bit_count()*(m.bit_count()-1) for m in lines) == len(pts)*(len(pts)-1)
    return len(pts),lines,[]

class Search:
    # Necessary line conditions, all-unsafe constraints, and lazy exact flat checks.
    def __init__(self,n,lines,planes,r,unsafe=True):
        self.n,self.r,self.lines,self.planes = n,r,lines,planes
        self.x = x = [[1+i*r+c for c in range(r)] for i in range(n)]
        self.top = n*r
        self.s = s = Solver(name='g4')
        self.add = add = s.add_clause
        for row in x:
            for a,b in combinations(row,2):
                add([-a,-b])
        for c in range(r):
            add([row[c] for row in x])
        for row,other in combinations(x,2):
            add([-row[0],-other[0]])
        # Sort the nonsingleton-label candidates by their first element.
        for i in range(n):
            for c in range(2,r):
                add([-x[i][c]]+[x[j][c-1] for j in range(i)])
        bad = [[[] for c in range(r)] for i in range(n)]
        for line in lines:
            L = list(bits(line))
            if len(L)==2:
                for c in range(1,r):
                    add([-x[L[0]][c],-x[L[1]][c]])
                continue
            present = []
            for c in range(r):
                u = self.var()
                present.append(u)
                row = [x[i][c] for i in L]
                add([-u]+row)
                for a in row: add([-a,u])
            for a,b,d in combinations(present,3):
                add([-a,-b,-d])
            multis = []
            for c in range(1,r):
                v = self.var()
                multis.append(v)
                row = [x[i][c] for i in L]
                for a,b in combinations(row,2):
                    add([-a,-b,v])
                for j in range(len(row)):
                    add([-v]+row[:j]+row[j+1:])
                add([-v]+present[:c]+present[c+1:])
                for i in L:
                    for d in range(r):
                        if d!=c: bad[i][d].append(v)
            for a,b in combinations(multis,2):
                add([-a,-b])
        if unsafe:
            for i in range(n):
                for c in range(r):
                    add([-x[i][c]]+bad[i][c])
        self.cuts = 0

    def var(self):
        self.top += 1
        return self.top

    def find(self,assumptions=(),budget=10000,deadline=None):
        # SAT, UNSAT, or UNKNOWN; UNSAT here is exact, never a budget expiry.
        while deadline is None or monotonic()<deadline:
            self.s.conf_budget(budget)
            z = self.s.solve_limited(assumptions=assumptions)
            if z is None: return "UNKNOWN",None
            if not z: return "UNSAT",None
            model = set(self.s.get_model())
            B = [sum(1<<i for i in range(self.n) if self.x[i][c] in model)
                 for c in range(self.r)]
            invalid = 0
            for H in self.planes:
                parts = [m&H for m in B]
                active = [c for c,m in enumerate(parts) if m]
                if len(active)>3:
                    self.add([-self.x[next(bits(parts[c]))][c] for c in active])
                    invalid += 1
                elif active and not any(m.bit_count()==1 for m in parts):
                    # Keeping these two witnesses of each active color and
                    # introducing no missing color preserves this violation.
                    cut = [-self.x[i][c] for c in active for i in list(bits(parts[c]))[:2]]
                    cut += [self.x[i][c] for c,m in enumerate(parts) if not m for i in bits(H)]
                    self.add(cut)
                    invalid += 1
            if not invalid:
                return "SAT",B
            self.cuts += invalid
        return "UNKNOWN",None
'''
with open(os.path.join(work,"e8.py"),"w") as f:
    f.write(module)
print("WORK",work,flush=True)
exec(compile(module,"e8.py","exec"))
from collections import Counter
t0=time.monotonic()
for k,h in enumerate(hosts):
    tally=Counter()
    for e in range(len(h["forms"])):
        n,lines,planes=contraction(h,e)
        s=Search(n,lines,planes,3)
        status,B=s.find(budget=15000,deadline=t0+105)
        s.s.delete()
        tally[n,status]+=1
        if B:
            print("rank3 core",k,e,[list(bits(m)) for m in B],flush=True)
    print("contractions",k,sorted(tally.items()),round(time.monotonic()-t0,2),flush=True)
for k,h in enumerate(hosts):
    n=len(h["forms"])
    s=Search(n,h["lines"],h["planes"],4)
    status,B=s.find(budget=16000,deadline=t0+235)
    print("rank4",k,status,[list(bits(m)) for m in B] if B else None,
          "conflicts",s.s.accum_stats()["conflicts"],"plane cuts",s.cuts,
          "elapsed",round(time.monotonic()-t0,2),flush=True)
    s.s.delete()
```
