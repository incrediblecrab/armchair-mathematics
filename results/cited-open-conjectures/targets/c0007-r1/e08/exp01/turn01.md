```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="ap6credits_"))
module = work / "credits.py"
module.write_text(r'''
from itertools import combinations
from pysat.card import CardEnc, EncType

def scan(n, blue):
    marked, blocked = set(), set()
    A, M, C, D = set(), set(), set(), set()
    for j in reversed(range(n)):
        S = [i for i in range(j) if (i,j) in blue]
        if blocked.intersection(S):
            return None
        if not S:
            continue
        A.add(j)
        old = [i for i in S if i in marked]
        if old:
            b = old[0]
            if b != S[0]:
                C.add(j)
            D.update(old[1:])
            blocked.update(i for i in S if i > b)
        marked.update(S[1:])
        M.update(S[1:])
    assert len(blue) == sum(map(len, (A,M,C,D)))
    return A,M,C,D

def direct(n, blue):
    red5 = sum(all(e not in blue for e in combinations(q,2))
               for q in combinations(range(n),5))
    ap6 = sum(all(e in blue for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
              for a,b,c,d,e,f in combinations(range(n),6))
    return red5, ap6

class Instance:
    def __init__(self,n=25):
        self.n = n
        self.top = 1
        self.cnf = [[1]]
        self.x = {e:self.new() for e in combinations(range(n),2)}
        self.slots = {}
        self.cache = {}
        self.build()

    def new(self):
        self.top += 1
        return self.top

    def clause(self,*ls):
        a = set(ls)
        if 1 in a or any(-i in a for i in a):
            return
        a.discard(-1)
        self.cnf.append(sorted(a,key=abs))

    def OR(self,*ls):
        a = set(ls)
        if 1 in a or any(-i in a for i in a):
            return 1
        a.discard(-1)
        if not a:
            return -1
        if len(a)==1:
            return next(iter(a))
        key = tuple(sorted(a))
        if key not in self.cache:
            v = self.cache[key] = self.new()
            self.cnf.append([-v,*key])
            self.cnf.extend([v,-i] for i in key)
        return self.cache[key]

    def AND(self,*ls):
        return -self.OR(*(-l for l in ls))

    def card(self,ls,k,atleast=False):
        ls = list(ls)
        f = CardEnc.atleast if atleast else CardEnc.atmost
        z = f(lits=ls,bound=k,top_id=self.top,encoding=EncType.seqcounter)
        self.top = max(self.top,z.nv)
        self.cnf.extend(z.clauses)

    def build(self):
        n,x = self.n,self.x
        marked,blocked = [-1]*n,[-1]*n
        earnedD = [-1]*n
        badblock = [[] for _ in range(n)]
        for j in range(n-1,0,-1):
            u,v = -1,-1
            termsC, marked_min = [],[]
            # cut[t] says at least t of the rows strictly before i are blocked.
            cut = [1,-1,-1,-1]
            for i in range(j):
                g,m,z = x[i,j],marked[i],blocked[i]
                self.clause(-g,-z)
                self.clause(-z,-cut[3])
                for t,lim in enumerate((18,12,5)):
                    if j-i>lim:
                        self.clause(-z,-cut[t])
                # Earlier blocked rows extend any red clique in [i,j].
                # Only list cliques with endpoints i,j; every smaller interval
                # is itself processed at its right endpoint.
                for t in (1,2,3):
                    if cut[t] == -1:
                        continue
                    for middle in combinations(range(i+1,j),3-t):
                        q = (i,*middle,j)
                        self.clause(-cut[t],*(x[e] for e in combinations(q,2)))
                cut = [1]+[self.OR(cut[t],self.AND(z,cut[t-1]))
                            for t in (1,2,3)]

                ismarked = self.AND(g,m)
                termsC.append(self.AND(ismarked,u,-v))
                marked_min.append(self.AND(ismarked,-u))
                blocknow = self.AND(g,v)
                earnedD[i] = self.OR(earnedD[i],self.AND(blocknow,m))
                badblock[i].append(self.AND(blocknow,-m))
                blocked[i] = self.OR(z,blocknow)
                marked[i] = self.OR(m,self.AND(g,u))
                u,v = self.OR(u,g),self.OR(v,ismarked)

            self.slots["A",j] = u
            c = self.OR(*termsC)
            if 2 <= j <= n-2:
                self.slots["C",j] = c
                for h in marked_min:
                    self.clause(-h,-c)
            else:
                assert c == -1
        for i in range(1,n-1):
            self.slots["M",i] = marked[i]
        for i in range(2,n-2):
            self.slots["D",i] = earnedD[i]
            for h in badblock[i]:
                self.clause(-h,-earnedD[i])
        for q in combinations(range(n),5):
            self.clause(*(x[e] for e in combinations(q,2)))
        if n>19:
            for i in range(n):
                self.card([x[min(i,j),max(i,j)] for j in range(n) if i!=j],
                          n-19,atleast=True)

    def budget(self,e):
        missed = [-s for s in self.slots.values()]
        d = len(missed)-e
        if d==0:
            self.cnf.extend([-s] for s in missed)
        else:
            self.card(missed,d)
            self.card(missed,d,atleast=True)
''')
sys.path.insert(0,str(work))
from credits import scan,direct,Instance
from pysat.solvers import Solver
from threading import Timer
from time import monotonic
from collections import Counter

edges = list(combinations(range(6),2))
stats = Counter()
for mask in range(1<<15):
    blue = {e for i,e in enumerate(edges) if mask>>i&1}
    hit = all(e in blue for e in ((0,5),(1,5),(1,4),(2,4),(2,3)))
    charges = scan(6,blue)
    assert (charges is None) == hit
    stats["rejected" if hit else "accepted"] += 1
    if not hit:
        for slots,eligible in zip(charges,(range(1,6),range(1,5),range(2,5),range(2,4))):
            assert slots <= set(eligible)
print("six-vertex state-machine check:",dict(stats),flush=True)

red = 0x55295ebbc1a0570
block = {e for i,e in enumerate(combinations(range(12),2)) if not (red>>i&1)}
blue = block | {(i+12,j+12) for i,j in block}
charges = scan(24,blue)
assert charges is not None
print("24-vertex control: blue, charge counts, direct (red K5,blue AP6):",
      len(blue),tuple(map(len,charges)),direct(24,blue),flush=True)
print("reusable module:",module,flush=True)

I = Instance()
assert Counter(t for t,i in I.slots)=={"A":24,"M":23,"C":22,"D":21}
I.budget(90)
print("budget 90: variables, clauses:",I.top,len(I.cnf),flush=True)
with Solver(name="g4",bootstrap_with=I.cnf) as solver:
    timer = Timer(205,solver.interrupt)
    start = monotonic()
    timer.start()
    try:
        ans = solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("budget 90:",{True:"SAT",False:"UNSAT (proof not yet checked)",None:"UNKNOWN"}[ans],
          "seconds",round(monotonic()-start,2),"stats",solver.accum_stats(),flush=True)
    if ans is True:
        model = set(solver.get_model())
        blue = {p for p,v in I.x.items() if v in model}
        result = direct(25,blue)
        assert len(blue)==90 and result==(0,0)
        print("red mask",hex(sum(1<<i for i,p in enumerate(combinations(range(25),2))
                                  if p not in blue)),
              "five-sets 53130; six-sets 177100; hits",result)
```
