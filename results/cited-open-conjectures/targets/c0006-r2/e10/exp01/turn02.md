```python
from pathlib import Path
import sys, time
work = Path("/tmp/normalized-mc4-ap9-l26djczv")
sys.path.insert(0, str(work))
src = r'''
import hashlib, threading, time
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from pysat.solvers import Solver
from search import Instance, certificate

ROOT = Path(__file__).parent
AP = (0,8,1,7,2,6,3,5,4)
GOOD = {m:set(range(1<<m)) for m in range(9)}
GOOD[9] = set()
for w in range(512):
    # Bit 0 at a vertex means source, bit 1 means sink.
    # In the maximal possible red graph, only source -> later sink is red.
    def red(i,j):
        i,j=sorted((i,j))
        return not ((w>>i)&1) and ((w>>j)&1)
    if any(red(i,j) for i,j in zip(AP,AP[1:])):
        GOOD[9].add(w)
for m in range(10,17):
    prev=GOOD[m-1]
    GOOD[m]={w for w in range(1<<m)
             if all(((w&((1<<i)-1)) | ((w>>(i+1))<<i)) in prev for i in range(m))}

def wordcut(f):
    m=f.q-1
    if m<9: return
    def fresh():
        f.top+=1
        return f.top
    label=[fresh() for _ in range(m)]
    for a,b in combinations(range(m),2):
        r=f.e[a+1,b+1]
        f.add(-r,-label[a]); f.add(-r,label[b])
    nodes={}
    def build(i,ws):
        if not ws: return -f.T
        if len(ws)==1<<(m-i): return f.T
        lo=build(i+1,[w>>1 for w in ws if not w&1])
        hi=build(i+1,[w>>1 for w in ws if w&1])
        if lo==hi: return lo
        key=i,lo,hi
        if key not in nodes:
            x=nodes[key]=fresh(); b=label[i]
            f.add(-x,b,lo); f.add(-x,-b,hi)
            f.add(x,b,-lo); f.add(x,-b,-hi)
        return nodes[key]
    f.add(build(0,list(GOOD[m])))

def verify(clauses, proof, limit):
    additions=0
    start=time.monotonic()
    with Solver(name='m22', bootstrap_with=clauses) as chk:
        for line in proof:
            if line.startswith('d '): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=chk.propagate(assumptions=[-u for u in c])
            if ok:
                return ('NOT-RUP',additions,c[:8])
            additions+=1
            if not c: return ('CHECKED',additions,round(time.monotonic()-start,2))
            chk.add_clause(c)
            if additions%512==0 and time.monotonic()-start>limit:
                return ('CHECK-TIMEOUT',additions)
    return ('NO-EMPTY',additions)

def run(q,p,cut,budget,seconds,checklimit=28,tag=""):
    f=Instance(28,q)
    if cut: wordcut(f)
    clauses=f.cl+[[u] for u in f.p_units(p)]
    ts=time.monotonic()
    with Solver(name="g4",bootstrap_with=clauses,with_proof=True) as s:
        timer=threading.Timer(seconds,s.interrupt); timer.start()
        s.conf_budget(budget)
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join(); s.clear_interrupt()
        print("q,p,cut",q,p,cut, {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-ts,2),flush=True)
        if ans:
            rows=f.rows(s.get_model())
            counts=certificate(rows)
            print("ROWS"," ".join(f"{r:x}" for r in rows),"red,MC4,AP9",counts,flush=True)
            assert counts[1:]==(0,0)
        elif ans is False:
            proof=s.get_proof()
            prefix=ROOT/f"q{q}-p{p}-w{int(cut)}{tag}"
            cnf=(f"p cnf {f.top} {len(clauses)}\n"+
                 "".join(" ".join(map(str,c))+" 0\n" for c in clauses)).encode()
            drup=("\n".join(proof)+"\n").encode()
            prefix.with_suffix(".cnf").write_bytes(cnf)
            prefix.with_suffix(".drup").write_bytes(drup)
            print("proof",prefix.name,"sha256",hashlib.sha256(cnf).hexdigest(),
                  hashlib.sha256(drup).hexdigest(),flush=True)
            print("verification",verify(clauses,proof,checklimit),flush=True)
        return ans
'''
(work/"audit.py").write_text(src)
from audit import GOOD, run
print("AP9-compatible source/sink words on the forced red prefix:",
      [(m,len(GOOD[m])) for m in range(9,17)],flush=True)
start=time.monotonic()
for q,p,cut,budget,secs in [
    (17,None,True,350000,18),(16,None,True,750000,32),
    (15,None,True,750000,32),(14,None,True,350000,15),
    (17,None,False,250000,14),(16,27,True,150000,7),
    (15,27,True,150000,7),(14,27,True,150000,7),
    (13,27,True,150000,7),(12,27,True,150000,7)]:
    if time.monotonic()-start>240: break
    if run(q,p,cut,budget,secs,checklimit=18): break
```
