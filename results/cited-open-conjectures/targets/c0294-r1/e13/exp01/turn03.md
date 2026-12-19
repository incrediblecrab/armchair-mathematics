```python
from pathlib import Path
from itertools import combinations_with_replacement
from time import monotonic
import sys
work = Path("/tmp/k5charge-ctdgso_l")
sys.path.insert(0,str(work))
from struct5 import Test, run
from pysat.solvers import Solver
from ast import literal_eval

certsrc = r'''
from struct5 import Test, ham
from pysat.solvers import Solver
from itertools import combinations
from pathlib import Path
from time import monotonic
from ast import literal_eval
import zlib, hashlib
root=Path(__file__).resolve().parent

def certify(clauses, proof):
    # Independent RUP replay: no search, RAT steps, or trusted solver verdict.
    adds=0
    with Solver(name='m22',bootstrap_with=clauses) as ck:
        for line in proof:
            if line.startswith('d '): continue
            row=list(map(int,line.split()))
            assert row.pop()==0
            assert not ck.propagate(assumptions=[-a for a in row])[0], row
            ck.add_clause(row)
            adds+=1
        assert not ck.propagate()[0], 'no final unit contradiction'
    return adds

def store(t, blocks, proof, name):
    cl=t.cl[:]
    for H in blocks:
        U=set(H)
        assert len(U)==len(H) and sum(set(C)<=U for C in t.cycles)>=2
        assert U==set().union(*(set(C) for C in t.cycles if set(C)<=U))
        cl.append([-t.e[u,v] for u,v in zip(H,H[1:]+H[:1])])
    adds=certify(cl,proof)
    path=root/(name+'.rupz')
    data=(repr(blocks)+'\n'+'\n'.join(proof)+'\n').encode()
    path.write_bytes(zlib.compress(data,3))
    return adds

def test(lengths, mode, budget=20000, name='g4', limit=150):
    tag=mode+'-'+'-'.join(map(str,lengths))
    if (root/(tag+'.rupz')).exists(): return 'done',0,0
    t=Test(lengths,mode)
    path=root/(tag+'.blocks')
    blocks=literal_eval(path.read_text()) if path.exists() else []
    cls=t.cl+[[-t.e[u,v] for u,v in zip(H,H[1:]+H[:1])] for H in blocks]
    start=monotonic()
    with Solver(name=name,bootstrap_with=cls,with_proof=True) as sol:
        while True:
            sol.conf_budget(budget)
            sat=sol.solve_limited()
            if sat is False:
                if cls==t.cl or len(cls)==len(t.cl)+len(blocks):
                    proof=sol.get_proof()
                else:
                    # Fresh static input also makes the proof independent of search history.
                    with Solver(name=name,bootstrap_with=t.cl+
                                [[-t.e[u,v] for u,v in zip(H,H[1:]+H[:1])] for H in blocks],
                                with_proof=True) as fresh:
                        assert not fresh.solve()
                        proof=fresh.get_proof()
                a=store(t,blocks,proof,tag)
                return 'unsat',len(blocks),a
            if sat is None or monotonic()-start>10 or len(blocks)>=limit:
                path.write_text(repr(blocks))
                return 'pending',len(blocks),0
            m=set(sol.get_model())
            arcs={xy for xy,z in t.e.items() if z in m}
            found=[]
            for k in range(2,len(lengths)+1):
                for sub in combinations(t.cycles,k):
                    H=ham(sum(sub,()),arcs)
                    if H:
                        assert all(uv in arcs for uv in zip(H,H[1:]+H[:1]))
                        found.append(H)
                if found: break
            if not found: raise ValueError(('unmergeable',lengths,mode,sorted(arcs)))
            for H in found:
                sol.add_clause([-t.e[u,v] for u,v in zip(H,H[1:]+H[:1])])
                blocks.append(H)
'''
(work/"cert5.py").write_text(certsrc)
from cert5 import test
from collections import Counter
pairs=[q for q in combinations_with_replacement(range(3,23),2)
       if sum(q)<=22 or sum(q)==25]
triples=[q for q in combinations_with_replacement(range(3,20),3)
         if sum(q)<=22 or sum(q)==25]
start=monotonic()
for mode, shapes in [('bothgood',pairs),('ring',triples),('bothbad',pairs)]:
    cnt=Counter()
    pending=[]
    for q in shapes:
        if monotonic()-start>190: break
        status,b,a=test(q,mode,budget=18000)
        cnt[status]+=1
        cnt['blocks']+=b
        cnt['rup']+=a
        if status=='pending': pending.append(q)
    print(mode,len(shapes),dict(cnt),"pending",pending,"time",round(monotonic()-start,1),flush=True)
```
