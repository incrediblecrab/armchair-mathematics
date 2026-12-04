```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="peel40_"))
module = work / "experiment.py"
module.write_text(r'''
from itertools import combinations
from functools import lru_cache
from threading import Timer
from pysat.solvers import Solver

N = 40
edges = list(combinations(range(N), 2))
ends = list(combinations(range(5), 2))
# Orient the right mask from the outside inward, so reflection swaps the masks.
blocks = [ends, [(39-j,39-i) for i,j in ends]]

class Experiment:
    def __init__(self):
        self.solver = Solver(name='g4')
        self.top = 0
        self.x = {e:self.new() for e in edges}
        self.slots = []
        self.empty = []
        self.outempty = []
        for start in (0,1):
            live = {e:-x for e,x in self.x.items()}
            slots = []
            lo,hi = 0,39
            for t in range(8):
                col = (start+t)%2
                groups = ([(j,[(i,j) for i in range(lo,j)]) for j in range(lo+1,hi+1)]
                          if col else
                          [(i,[(i,j) for j in range(hi,i,-1)]) for i in range(lo,hi)])
                nxt = {}
                for v,group in groups:
                    seen = None
                    for e in group:
                        q = live.get(e)
                        if q is None:
                            continue
                        if seen is None:
                            seen = q
                        else:
                            nxt[e] = self.and2(q,seen)
                            seen = self.or2(q,seen)
                    assert seen is not None
                    endpoint = (v<=4 if col else v>=35)
                    slots.append((col,v,t//2,seen,endpoint))
                live = nxt
                if col: lo += 1
                else: hi -= 1
            for q in live.values():
                self.add(-q)
            assert len(slots)==284 and sum(a[-1] for a in slots)==20
            self.slots.append(slots)
            self.empty.append(self.total([-q for _,_,_,q,_ in slots],5))
            self.outempty.append(self.total([-q for _,_,_,q,ep in slots if not ep],5))
            last = {}
            for col,v,k,q,ep in slots:
                if (col,v) in last:
                    self.add(-q,last[col,v])
                last[col,v] = q

        # Exact unary counts: red degree = 14 + deficit from blue degree 25.
        extra = []
        for v in range(N):
            d = self.total([-self.edge(v,w) for w in range(N) if v!=w],23)
            self.add(d[13])
            self.add(-d[22])
            extra.extend(d[14:22])
        self.deficit = self.total(extra,9)

        # Reachability uses EXACTLY two or three increasing blue edges.
        # A three-edge path followed by a blue edge cannot have a blue closing edge.
        for a in range(N-4):
            prev = {v:self.edge(a,v) for v in range(a+1,N)}
            for length in (2,3):
                cur = {}
                for w in range(a+length,N-(4-length)):
                    q = self.new()
                    cur[w] = q
                    for v,p in prev.items():
                        if v<w: self.add(-p,-self.edge(v,w),q)
                prev = cur
            for v,p in prev.items():
                for w in range(v+1,N):
                    self.add(-p,-self.edge(v,w),-self.edge(a,w))

    def new(self):
        self.top += 1
        return self.top

    def add(self,*lits):
        self.solver.add_clause(lits)

    def edge(self,i,j):
        return self.x[(i,j) if i<j else (j,i)]

    def and2(self,a,b):
        q = self.new()
        self.add(-q,a); self.add(-q,b); self.add(q,-a,-b)
        return q

    def or2(self,a,b):
        q = self.new()
        self.add(q,-a); self.add(q,-b); self.add(-q,a,b)
        return q

    def total(self,A,cap):
        if len(A)<=1: return A
        k = len(A)//2
        a,b = self.total(A[:k],cap),self.total(A[k:],cap)
        c = [self.new() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(min(len(b),len(c)-i)+1):
                m = i+j
                if m:
                    self.add(*([-a[i-1]] if i else []),
                             *([-b[j-1]] if j else []),c[m-1])
                if m<len(c):
                    self.add(*([a[i]] if i<len(a) else []),
                             *([b[j]] if j<len(b) else []),-c[m])
        return c

    @staticmethod
    def equal(u,k):
        return ([u[k-1]] if k else []) + ([-u[k]] if k<len(u) else [])

    def assumptions(self,s,L,R):
        h = L.bit_count()+R.bit_count()
        assert 0<=h<=s<=4
        asm = self.equal(self.deficit,8-2*s)
        masks = (L,R)
        for mask,es in zip(masks,blocks):
            for k,e in enumerate(es):
                x = self.x[e]
                asm.append(x if (mask>>k)&1 else -x)
        for slots,emp,out in zip(self.slots,self.empty,self.outempty):
            asm.extend(self.equal(emp,s))
            asm.append(-out[s-h])
            for col,v,k,q,ep in slots:
                if not ep:
                    if h==s: asm.append(q)
                    continue
                side = 0 if col else 1
                m = sum(not ((masks[side]>>j)&1)
                        for j,e in enumerate(blocks[side]) if e[col]==v)
                if k>=m: asm.append(-q)
                elif h==s: asm.append(q)
        return asm

    def run(self,s,L,R,seconds):
        asm = self.assumptions(s,L,R)
        timer = Timer(seconds,self.solver.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = self.solver.solve_limited(assumptions=asm,expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            self.solver.clear_interrupt()
        if ans is True:
            positive = {x for x in self.solver.get_model() if x>0}
            blue = {e for e,x in self.x.items() if x in positive}
            cert = certificate(blue)
            print("SAT independent (I,R,C):",cert,flush=True)
            assert cert==(0,0,0)
            assert len(blue)==496+s
            print("BLUE:",sorted(blue),flush=True)
        return 'SAT' if ans is True else 'UNSAT' if ans is False else 'TIMEOUT'

def certificate(blue):
    # Grow inward from the two extreme vertices, counting sorted subsets once.
    @lru_cache(None)
    def paths(i,j,k,d):
        if (i,j) in blue: return 0
        if k==2: return 1
        if d==0: return sum(paths(v,j,k-1,1) for v in range(i+1,j))
        return sum(paths(i,v,k-1,0) for v in range(i+1,j))
    I,R = (sum(paths(i,j,10,d) for i,j in edges) for d in (0,1))
    C = sum((a,b) in blue and (b,c) in blue and (c,d) in blue
            and (d,e) in blue and (a,e) in blue
            for a,b,c,d,e in combinations(range(N),5))
    return I,R,C

def pairs(h):
    levels = [[m for m in range(1024) if m.bit_count()==k] for k in range(h+1)]
    return [(l,r) for k in range(h+1) for l in levels[k] for r in levels[h-k] if l<=r]
''', encoding="ascii")

import sys, time
sys.path.insert(0,str(work))
from experiment import Experiment, pairs
print("MODULE",module,flush=True)
print("Reflection orbits by h:",[len(pairs(h)) for h in range(5)],flush=True)
E = Experiment()
print("CNF variables, clauses:",E.top,E.solver.nof_clauses(),flush=True)
# Start on the tight diagonal, then distinguish slack from tightness on the same masks.
cases = [(0,0,0),(1,0,8),(2,8,8),(3,8,520),(4,520,520),
         (1,0,0),(2,0,8),(3,8,8),(4,8,520)]
for s,l,r in cases:
    t = time.monotonic()
    status = E.run(s,l,r,18)
    print("s,L,R,status,seconds:",s,l,r,status,round(time.monotonic()-t,2),flush=True)
    if status=="SAT": break
```
