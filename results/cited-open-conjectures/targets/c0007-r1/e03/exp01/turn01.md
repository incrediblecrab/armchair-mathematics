```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="ap6-endpoints-", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
from itertools import combinations as C
from pathlib import Path
from threading import Timer
from time import monotonic
from hashlib import sha256
import gzip
from pysat.solvers import Glucose4, Minisat22

ROOT = Path(__file__).resolve().parent
I = tuple(range(2, 25))
ALL = tuple(range(1, 26))
PAIRS = tuple(C(ALL, 2))
SEED = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800", 16)
SEEDBLUE = {p for i,p in enumerate(PAIRS) if not (SEED >> i) & 1}

class CNF:
    def __init__(self):
        self.n = 0
        self.cl = []
    def new(self):
        self.n += 1
        return self.n
    @staticmethod
    def neg(x):
        return not x if type(x) is bool else -x
    def clause(self, *xs):
        ls = set()
        for x in xs:
            if type(x) is bool:
                if x:
                    return
            elif -x in ls:
                return
            else:
                ls.add(x)
        self.cl.append(sorted(ls, key=lambda x: (abs(x), x)))
    def either(self, x, y):
        if type(x) is bool:
            return True if x else y
        if type(y) is bool:
            return True if y else x
        if x == y:
            return x
        z = self.new()
        self.clause(-x,z)
        self.clause(-y,z)
        self.clause(x,y,-z)
        return z
    def both(self, x, y):
        return self.neg(self.either(self.neg(x), self.neg(y)))

def formula(a):
    f = CNF()
    E = {p:f.new() for p in C(I,2)}
    row_edge = dict.fromkeys(I, False)
    row_ap4 = dict.fromkeys(I, False)
    left = {}
    for j in I:
        suffix_short = suffix_long = False
        for i in reversed(range(2,j)):
            edge = E[i,j]
            # Each suffix refers strictly to rows larger than i.
            f.clause(-edge, f.neg(suffix_long))
            short = f.both(edge, row_edge[i])       # i-d, i-j; i<d<j
            ap4 = f.both(edge, suffix_short)        # i,j,c,d
            long = f.both(edge, row_ap4[i])         # j,i,e,c,d
            row_edge[i] = f.either(row_edge[i], edge)
            row_ap4[i] = f.either(row_ap4[i], ap4)
            suffix_short = f.either(suffix_short, short)
            suffix_long = f.either(suffix_long, long)
        left[j] = f.neg(suffix_long)
    blue = dict(E)
    for j in I:
        blue[1,j] = left[j]
        blue[j,25] = True if j == a else f.neg(row_ap4[j]) if j > a else False
    blue[1,25] = (a == 1)
    # A single schema includes interior K5, endpoint K4, and common K3 tests.
    for s in C(ALL,5):
        f.clause(*(blue[p] for p in C(s,2)))
    return f,E,blue

def canonical(B, a):
    B = set(B)
    tails = [(b,e) for b,c,d,e in C(I,4)
             if {(b,e),(c,e),(c,d)} <= B]
    T = {b for b,e in tails}
    L = {j for j in I if not any(e<j and (b,j) in B for b,e in tails)}
    return (B | {(1,j) for j in L} | {(a,25)}
            | {(j,25) for j in I if j>a and j not in T})

def certificate(B):
    red5 = sum(all(p not in B for p in C(s,2)) for s in C(ALL,5))
    blue6 = sum((x,f) in B and (b,f) in B and (b,e) in B and
                (c,e) in B and (c,d) in B for x,b,c,d,e,f in C(ALL,6))
    mask = sum(1<<i for i,p in enumerate(PAIRS) if p not in B)
    return red5,blue6,hex(mask)

def check_rup(clauses, proof):
    # Ignore deletions: retaining previously justified clauses preserves RUP.
    with Minisat22() as m:
        conflict = False
        for c in clauses:
            if not m.add_clause(c, no_return=False):
                conflict = True
                break
        for n,line in enumerate(proof,1):
            t = line.split()
            if not t or t[0] == "d":
                continue
            assert t[-1] == "0"
            c = list(map(int,t[:-1]))
            if not conflict and m.propagate(assumptions=[-x for x in c])[0]:
                return False,n
            if not c:
                return True,n
            if not conflict:
                conflict = not m.add_clause(c, no_return=False)
    return False,0

def trial(a, seconds, seed=True):
    f,E,blue = formula(a)
    with Glucose4(bootstrap_with=f.cl, with_proof=True) as g:
        if seed:
            g.set_phases([v if p in SEEDBLUE else -v for p,v in E.items()])
        timer = Timer(seconds,g.interrupt)
        t = monotonic()
        timer.start()
        try:
            res = g.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("case",a,"vars",f.n,"clauses",len(f.cl),"result",res,
              "conflicts",g.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),
              flush=True)
        if res is True:
            pos = {v for v in g.get_model() if v>0}
            B = canonical({p for p,v in E.items() if v in pos},a)
            assert B == {p for p,v in blue.items() if
                         (v if type(v) is bool else (v in pos if v>0 else -v not in pos))}
            cert = certificate(B)
            print("SAT certificate",a,cert,flush=True)
            assert cert[:2] == (0,0)
            (ROOT/f"case{a}.mask").write_text(cert[2]+"\n")
        elif res is False:
            proof = g.get_proof()
            data = ("\n".join(proof)+"\n").encode()
            with gzip.open(ROOT/f"case{a}.drat.gz","wb") as out:
                out.write(data)
            ok,step = check_rup(f.cl,proof)
            print("proof",a,"RUP",ok,"step",step,"lines",len(proof),
                  "sha256",sha256(data).hexdigest(),flush=True)
            if ok:
                (ROOT/f"case{a}.checked").write_text(sha256(data).hexdigest()+"\n")
        return res
'''
(work / "experiment.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import experiment as ex

inside = {p for p in ex.SEEDBLUE if p[0]>1 and p[1]<25}
seed_counts = [ex.certificate(ex.canonical(inside,a))[:2] for a in range(1,25)]
print("canonical seed (red K5,blue AP6), indexed by a=1..24:", seed_counts, flush=True)
for a in [24,1,23,2,22,3,21,4,20,5,19,6,18,7,17,8,16,9,15,10,14,11,13,12]:
    if ex.trial(a,6) is True:
        break
```
