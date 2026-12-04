```python
from pathlib import Path
import tempfile, sys, time
from itertools import combinations
from math import comb

work = Path(tempfile.mkdtemp(prefix="mc7-cut-", dir=".")).resolve()
print("WORK", work.name, flush=True)
src = r'''
from itertools import combinations
from math import comb
from pathlib import Path
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22
import gzip, json, time, hashlib

ROOT = Path(__file__).resolve().parent

class Instance:
    def __init__(self, n, c, fixed_q=None):
        self.n, self.c = n, c
        assert 4 <= c <= n-2
        V = range(1,n+1)
        self.pool = p = IDPool()
        self.cl = cl = []
        add = cl.append
        self.e = e = {(i,j):p.id(("red",i,j)) for i,j in combinations(V,2)}
        self.q = q = {i:p.id(("Q",i)) for i in V}
        add([q[c]])
        if fixed_q is None:
            for side,k in [(range(1,c),3),(range(c+1,n+1),2)]:
                cl.extend(CardEnc.equals([q[i] for i in side],bound=k,
                                         vpool=p,encoding=EncType.seqcounter).clauses)
        else:
            assert len(fixed_q)==6 and sorted(fixed_q)[3]==c
            for i in V:
                add([q[i] if i in fixed_q else -q[i]])
        for (i,j),v in e.items():
            if j <= c:
                add([-v,-q[i]])
            elif i >= c:
                add([-v,-q[j]])
            else:
                add([-v,-q[i],-q[j]])

        # A_s(i,j) allows the free outer endpoint to move inward:
        # odd s starts at i, even s starts at j. Only implications needed.
        A = {}
        for s in range(2,7):
            for d in range(s-1,n):
                for i in range(1,n-d+1):
                    j = i+d
                    u = A[s,i,j] = p.id(("blue",s,i,j))
                    inner = (i,j-1) if s%2==0 else (i+1,j)
                    shorter_interval = (i+1,j) if s%2==0 else (i,j-1)
                    if d >= s:
                        add([-A[(s,)+shorter_interval],u])
                    if s==2:
                        add([e[i,j],u])
                    else:
                        add([e[i,j],-A[(s-1,)+inner],u])
        for (i,j),v in e.items():
            if j-i>=6:
                add([v,-A[6,i+1,j]])

        # A red MC7 splits at its fourth vertex into two 3-edge paths
        # and a closing edge. Distinctness follows from increasing order.
        prev = e
        for t in (2,3):
            cur = {}
            for (i,j),v in e.items():
                if j-i<t: continue
                u = cur[i,j] = p.id(("redpath",t,i,j))
                for h in range(i+t-1,j):
                    add([-prev[i,h],-e[h,j],u])
            prev = cur
        for (i,j),v in e.items():
            for h in range(i+3,j-2):
                add([-prev[i,h],-prev[h,j],-v])

def count_direct(n, edges):
    r = [bytearray(n+1) for _ in range(n+1)]
    for i,j in edges:
        r[i][j]=1
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(range(1,n+1),7):
        if r[a,b] if False else False: pass
        mc += bool(r[a][b] and r[b][c] and r[c][d] and r[d][e]
                   and r[e][f] and r[f][g] and r[a][g])
        ap += not (r[a][g] or r[b][g] or r[b][f] or r[c][f]
                   or r[c][e] or r[d][e])
    return comb(n,7),mc,ap

def save_model(ins,model,name):
    pos=set(v for v in model if v>0)
    red=[ij for ij,v in ins.e.items() if v in pos]
    Q=[i for i,v in ins.q.items() if v in pos]
    assert len(Q)==6 and Q[3]==ins.c
    assert all((i<ins.c and i not in Q) or (j>ins.c and j not in Q) for i,j in red)
    counts=count_direct(ins.n,red)
    obj=dict(n=ins.n,c=ins.c,Q=Q,red=red,counts=counts)
    print("MODEL",json.dumps(obj,separators=(",",":")),flush=True)
    (ROOT/(name+".json")).write_text(json.dumps(obj))
    assert counts[1:]==(0,0)

def save_rup(cl,proof,name):
    # Deletions need not be applied: unit conflict persists in a superset.
    with Minisat22(bootstrap_with=cl) as check:
        steps=0
        for line in proof:
            if not line or line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row[-1]==0
            row=row[:-1]
            ok,_=check.propagate(assumptions=[-x for x in row])
            if ok: raise ValueError(("non-RUP",name,steps,row))
            check.add_clause(row)
            steps+=1
        assert not check.propagate()[0], ("no final conflict",name)
    nv=max((abs(x) for row in cl for x in row),default=0)
    for ext,lines in [(".cnf",[f"p cnf {nv} {len(cl)}"]+
                        [" ".join(map(str,row+[0])) for row in cl]),
                       (".drup",proof)]:
        with gzip.open(ROOT/(name+ext+".gz"),"wt") as f:
            for line in lines: f.write(line+"\n")
    return steps

def try_one(ins,budget,name):
    with Glucose4(bootstrap_with=ins.cl,with_proof=True) as sol:
        sol.conf_budget(budget)
        ans=sol.solve_limited()
        stats=sol.accum_stats()
        if ans is True: save_model(ins,sol.get_model(),name)
        if ans is False: print("RUP",name,save_rup(ins.cl,sol.get_proof(),name),flush=True)
        return ans,stats["conflicts"]
'''
src = src.replace("        if r[a,b] if False else False: pass\n","")
(work/"cut.py").write_text(src)
sys.path.insert(0,str(work))
from cut import Instance, try_one

# First probe every requested split without pinning any of the five other
# clique positions. A reached conflict budget is UNKNOWN, never UNSAT.
start=time.monotonic()
for c in [4,37]+list(range(5,37)):
    ins=Instance(39,c)
    ans,nconf=try_one(ins,1200,f"full-c{c}")
    print("c",c,"Q placements",comb(c-1,3)*comb(39-c,2),
          "result", {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
          "conflicts",nconf,"elapsed",round(time.monotonic()-start,1),flush=True)
    if ans is True: break
    if time.monotonic()-start>265: break
```
