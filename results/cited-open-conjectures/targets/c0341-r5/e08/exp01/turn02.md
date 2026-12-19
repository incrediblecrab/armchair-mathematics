```python
from pathlib import Path
import shutil
work = Path("/home/runner/work/_temp/w/d9experiment-pto0ed1r")
exec((work/"base.py").read_text())
print("native compiler:", shutil.which("g++") or shutil.which("clang++"), flush=True)

src = r'''
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from itertools import combinations
pool=IDPool()
sat=Solver(name="g4")
def clause(c): sat.add_clause(c)
def card(lits,k,sign=1,guard=None):
    if k>=len(lits): return
    for c in CardEnc.atmost([sign*l for l in lits],bound=k,vpool=pool,
                            encoding=EncType.seqcounter).clauses:
        clause(c if guard is None else [-guard]+c)
Y=[[pool.id(("v",v,c)) for c in range(7)] for v in range(20)]
for row in Y:
    card(row,3)
    card(row,4,-1)
for c,l in enumerate(Y[0]): clause([l if c<3 else -l])
GATE=[]
for j,(u,v) in enumerate(B):
    both=[pool.id(("both",j,c)) for c in range(7)]
    for h,a,b in zip(both,Y[u],Y[v]):
        clause([-h,a]); clause([-h,b]); clause([h,-a,-b])
    gates=[]
    for l in range(6):
        g=pool.id(("gate",j,l))
        gates.append(g)
        if l==0:
            for a,b in zip(Y[u],Y[v]):
                clause([-g,-a,b]);clause([-g,a,-b])
        elif l==1:
            for h in both: clause([-g,-h])
        elif l%2: card(both,l//2,guard=g)
        else: card(both,7-(3-l//2),-1,g)
    GATE.append(gates)
def satcolor(L):
    a=[GATE[j][l] for j,l in enumerate(L) if l<6]
    if not sat.solve(assumptions=a): return None
    pos=set(l for l in sat.get_model() if l>0)
    cols=[sum(1<<c for c,y in enumerate(row) if y in pos) for row in Y]
    assert all(c.bit_count()==3 for c in cols)
    cost=tuple(1+2*((cols[u]&cols[v]).bit_count()) if l%2
               else 2*(3-(cols[u]&cols[v]).bit_count()) for (u,v),l in zip(B,L))
    assert all(c<=l for c,l in zip(cost,L))
    return cost
'''
(work/"colorsat.py").write_text(src)
exec(src)

src2=r'''
def positive_vectors(p):
    low=tuple(2-((p>>j)&1) for j in range(30))
    rem=[((inc[u]&p).bit_count()-1)//2 for u in range(12)]
    L=list(low)
    def rec(todo):
        if not todo:
            yield tuple(L)
            return
        best=None
        for u in todo:
            avail=[(v,idx(u,v)) for v in D[u] if v in todo and rem[v]]
            cap=sum(rem[v] for v,j in avail)
            if rem[u]>cap: return
            key=(0 if rem[u]==0 or rem[u]==cap else
                 len(avail) if rem[u]==1 else len(avail)*(len(avail)+1)//2,u)
            if best is None or key<best[0]: best=key,u,avail
        key,u,avail=best
        r=rem[u]
        rest=todo-{u}
        if r==0:
            yield from rec(rest)
        elif r==1:
            for v,j in avail:
                rem[v]-=1;L[j]+=2
                yield from rec(rest)
                rem[v]+=1;L[j]-=2
        else:
            assert r==2
            for i,(v,j) in enumerate(avail):
                rem[v]-=1;L[j]+=2
                for w,h in avail[i:]:
                    if not rem[w]: continue
                    rem[w]-=1;L[h]+=2
                    yield from rec(rest)
                    rem[w]+=1;L[h]-=2
                rem[v]+=1;L[j]-=2
    yield from rec(set(range(12)))
'''
(work/"positive.py").write_text(src2)
exec(src2)
import time
R=[tuple(map(int,s.split())) for s in (work/"parities.txt").read_text().splitlines()]
print("total parity orbits, integral parity candidates:",len(R),sum(p.bit_count()%2==0 for p,n in R),flush=True)
start=time.monotonic()
hist=Counter()
fails=[]
for p,n in sorted(R,key=lambda z:(z[0].bit_count(),z[0])):
    k=p.bit_count()
    if k%2: continue
    low=tuple(2-((p>>j)&1) for j in range(30))
    c=satcolor(low)
    bank=[c] if c else []
    count=good=0
    for L in positive_vectors(p):
        count+=1
        if not c and not any(all(a<=b for a,b in zip(z,L)) for z in bank):
            z=satcolor(L)
            if z is None:
                fails.append((p,L))
                continue
            bank.append(z)
        good+=1
    hist[k,"cells"]+=int(count>0)
    hist[k,"base"]+=int(count>0 and c is not None)
    hist[k,"tested"]+=count
    hist[k,"labeled"]+=n*count
    hist[k,"pass"]+=good
    if time.monotonic()-start>240:
        print("stopped after",k,p,flush=True)
        break
else: print("completed all positive integer length cells",flush=True)
print("odd edges : nonempty cells, base-colorable cells, assignments/rep, labeled assignments, certified/rep")
for k in sorted({k for k,t in hist}):
    print(k,*[hist[k,t] for t in ("cells","base","tested","labeled","pass")])
print("uncertified:",len(fails),fails[:2],"seconds",round(time.monotonic()-start,1))
```
