```python
from pathlib import Path
w = Path("/tmp/k3n15-five-d5pvngpw")
src = r'''
import itertools, json, time
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

work = Path(__file__).resolve().parent
cases = json.loads((work / "cases.json").read_text())
jobs = [(f, m) for f in cases for m in f["marked"]]
V = range(15)
PP, QQ = range(7), range(7,15)
deletions = [frozenset(s) for i in range(3) for s in itertools.combinations(V,i)]
assert len(deletions) == 121

def graphcheck(A, skip=None):
    rows = [0]*15
    for i,j in A:
        if (i,j) != skip:
            rows[i] |= 1<<j
    def reach(start, live):
        seen = front = 1<<start
        while front:
            b = front & -front
            front -= b
            new = rows[b.bit_length()-1] & live & ~seen
            front |= new
            seen |= new
        return seen
    failed = set()
    for S in deletions:
        live = 32767 ^ sum(1<<s for s in S)
        for i in V:
            if live>>i & 1:
                x = reach(i,live)
                if x != live:
                    if skip is not None:
                        return [i for i in V if x>>i&1], sorted(S), [i for i in V if (live^x)>>i&1]
                    failed.add((x, live^x))
    return sorted(failed) if skip is None else None

def build(f, m):
    exc, mult, bounds = m
    E = [tuple(e) for e in f['edges']]
    heavy = set(E)
    pool = IDPool()
    cnf = []
    a = {(i,j):pool.id(('a',i,j)) for i in V for j in V
         if i != j and not(i>=7 and j<7)}
    def atmost(ls,k):
        if k<0: cnf.append([])
        elif k==0: cnf.extend([[-v] for v in ls])
        elif k<len(ls): cnf.extend(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def atleast(ls,k):
        if k>0: atmost([-v for v in ls],len(ls)-k)
    def equal(ls,k):
        atmost(ls,k)
        atleast(ls,k)
    for i in V:
        equal([v for (u,_),v in a.items() if u==i],(3 if i<7 else 4)-sum(u==i for u,_ in E))
        equal([v for (_,u),v in a.items() if u==i],(4+(i==exc) if i<7 else 3)-sum(u==i for _,u in E))
    equal([a[i,j] for i in PP for j in QQ],5)
    for S in deletions:
        if len(S)==2:
            cnf.append([a[i,j] for i in PP if i not in S for j in QQ if j not in S])
    X,Y = [],[]
    for t,(u,v) in enumerate(E):
        x,y,s = [[pool.id((z,t,i)) for i in V] for z in 'xys']
        X.append(x); Y.append(y)
        cnf.extend([[x[u]],[y[v]]])
        for i in V:
            cnf.extend([[x[i],y[i],s[i]],[-x[i],-y[i]],[-x[i],-s[i]],[-y[i],-s[i]]])
        equal(s,2)
        lo,hi = bounds[t]
        # With exactly two S, upper bounds follow from the opposite lower bounds.
        atleast(x,lo)
        atleast(y,13-hi)
        for i,j in E:
            if (i,j)!=(u,v): cnf.append([-x[i],-y[j]])
        for (i,j),var in a.items():
            cnf.append([-x[i],-y[j],-var])
    for t,(u,v) in enumerate(E):
        for r,(i,j) in enumerate(E[:t]):
            if u==i: cnf.extend([[-Y[t][b],-Y[r][b]] for b in V])
            if v==j: cnf.extend([[-X[t][b],-X[r][b]] for b in V])
    return E,a,cnf

def solve(job,budget=None,solver='cadical195'):
    start=time.monotonic()
    f,m=jobs[job]
    E,a,cnf=build(f,m)
    models=cuts=0
    with Solver(name=solver,bootstrap_with=cnf) as sl:
        while True:
            if budget is not None:
                sl.conf_budget(budget)
                ok=sl.solve_limited()
            else:
                ok=sl.solve()
            if ok is not True: break
            models+=1
            pos={v for v in sl.get_model() if v>0}
            A=sorted(set(E)|{e for e,l in a.items() if l in pos})
            assert len(A)==53 and all(sum(j==i for _,j in A)==(4+(i==m[0]) if i<7 else 3) and
                    sum(j==i for j,_ in A)==(3 if i<7 else 4) for i in V)
            bad=graphcheck(A)
            if not bad:
                witnesses=[graphcheck(A,e) for e in A]
                assert all(witnesses)
                for e,(x,s,y) in zip(A,witnesses):
                    assert [b for b in A if b[0] in x and b[1] in y]==[e]
                (work/'candidate.json').write_text(json.dumps(dict(job=job, adjacency=A,witnesses=witnesses)))
                break
            for x,y in bad:
                assert not any((x>>u&1) and (y>>v&1) for u,v in E)
                sl.add_clause([l for (u,v),l in a.items() if (x>>u&1) and (y>>v&1)])
            cuts+=len(bad)
        return dict(job=job,fid=f['fid'],exception=m[0],result=str(ok),
                    models=models,cuts=cuts,conflicts=sl.accum_stats()['conflicts'],
                    seconds=round(time.monotonic()-start,3))

if __name__=='__main__':
    for job in (0,40,80,120,159):
        print(solve(job,12000),flush=True)
'''
(w/"joint.py").write_text(src)
import subprocess, sys
subprocess.run([sys.executable,str(w/"joint.py")],check=True)
```
