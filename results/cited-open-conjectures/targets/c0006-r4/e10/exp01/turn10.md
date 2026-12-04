```python
from pathlib import Path
import tempfile, subprocess, sys

worker = r'''
from pathlib import Path
from itertools import combinations
from functools import cache
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver
import hashlib, sys, time

p=Path(sys.argv[1]); m=int(sys.argv[2]); n=5*m+3
cap=[m]*5+[1]*3
P=IDPool(); ID=P.id
F=CNF(); T=ID(("true",)); F.append([T])
def add(*xs):
    if T not in xs: F.append([v for v in xs if v!=-T])
def equiv(z,u,v,b):
    # z iff u or (v and b)
    add(-u,z); add(-v,-b,z); add(-z,u,v); add(-z,u,b)
def red(a,b):
    if 7 in (a,b): return min(a,b) in (3,5,6)
    return {a,b}!={5,6} and (a%5-b%5)%5 in (1,4)
W=[[ID(("w",i,a)) for a in range(8)] for i in range(n)]
for row in W:
    add(*row)
    for x,y in combinations(row,2): add(-x,-y)
for a in range(8):
    F.extend(CardEnc.atmost([row[a] for row in W],bound=cap[a],vpool=P,
                            encoding=EncType.seqcounter).clauses)
for i in range(n):
    for j in range(i+1,n): add(-W[i][6],-W[j][5])

@cache
def compatible(j,a):
    x=ID(("compatible",j,a))
    for b in range(8): add(-W[j][b],-x if red(a,b) else x)
    return x
rr,cc={},{}
def R(i,j,h): return T if h==0 else rr.get((i,j,h),-T)
def C(i,j,h): return cc.get((i,j,h),-T)
def hole(i,side,h): return ID(("hole",i,side,h))
for i in range(n):
    for j in reversed(range(i+1,n)):
        b=ID(("edge",i,j))
        for a,w in enumerate(W[i]):
            c=compatible(j,a); add(-w,-c,b); add(-w,c,-b)
        for h in range(1,min(m,i,n-j)+1):
            z=ID(("row",i,j,h)); rr[i,j,h]=z
            equiv(z,R(i,j+1,h),C(i-1,j,h),b)
            add(-z,R(i,j,h-1))
            if h>1: add(R(i,j+1,h-1),-z,hole(i,0,h-1))
        for h in range(1,min(m+1,i+1,n-j)+1):
            z=ID(("col",i,j,h)) if h<=m else -T
            if h<=m: cc[i,j,h]=z
            equiv(z,C(i-1,j,h),R(i,j+1,h-1),b)
            if h>1:
                add(-z,C(i,j,h-1))
                add(C(i-1,j,h-1),-z,hole(j,1,h-1))
holes=[]
for i in range(n):
    for side,k in enumerate((min(m,i,n-1-i),min(m,i,n-i))):
        for h in range(1,k+1):
            x=hole(i,side,h); holes.append(x)
            add(R(i,i+1,h) if side==0 else C(i-1,i,h),x)
edges=5*m*m+5*m+2
slack=len(holes)-(n*(n-1)//2-edges)
F.extend(CardEnc.atmost(holes,bound=slack,vpool=P,encoding=EncType.seqcounter).clauses)

# No cut-profile pruning, projected-clique clauses, or auxiliary degree bounds.
stem=p/str(m)
cnfname=str(stem)+".cnf"; F.to_file(cnfname)
print("m, variables, clauses, slots, slack, CNF sha256:",
      m,P.top,len(F.clauses),len(holes),slack,
      hashlib.sha256(Path(cnfname).read_bytes()).hexdigest(),flush=True)
start=time.monotonic()
with Solver(name="g4",bootstrap_with=F.clauses,with_proof=True) as s:
    ans=s.solve()
    print("m, SAT, conflicts, seconds:",m,ans,s.accum_stats()["conflicts"],
          round(time.monotonic()-start,1),flush=True)
    if ans:
        model=set(s.get_model())
        w=[next(a for a in range(8) if row[a] in model) for row in W]
        @cache
        def tail(lo,hi,prev,left,k):
            if k==0:return 1
            if hi-lo+1<k:return 0
            if left:return sum(tail(i+1,hi,w[i],False,k-1)
                               for i in range(lo,hi-k+2) if not red(prev,w[i]))
            return sum(tail(lo,i-1,w[i],True,k-1)
                       for i in range(lo+k-1,hi+1) if not red(prev,w[i]))
        t=2*m+2
        ap=sum(tail(i+1,n-1,w[i],False,t-1) for i in range(n-t+1))
        tr=sum(red(a,b) and red(b,c) and red(a,c) for a,b,c in combinations(w,3))
        ed=sum(red(a,b) for a,b in combinations(w,2))
        print("word, red edges, triangles, blue target:",''.join(map(str,w)),ed,tr,ap)
        assert [w.count(a) for a in range(8)]==cap and (ed,tr,ap)==(edges,0,0)
        sys.exit()
    proof=s.get_proof()
if not proof or proof[-1].strip()!="0": proof.append("0")
raw=("\n".join(proof)+"\n").encode()
Path(str(stem)+".drup").write_bytes(raw)
print("proof lines, SHA256:",len(proof),hashlib.sha256(raw).hexdigest(),flush=True)

# Check every addition by unit propagation in a different solver without
# invoking search. Ignoring deletions is sound for an addition-only RUP check.
with Solver(name="m22",bootstrap_with=F.clauses) as chk:
    checked=0
    for line in proof:
        if line.startswith("d "):continue
        vs=list(map(int,line.split()))
        assert vs[-1]==0
        cl=vs[:-1]
        ok,_=chk.propagate(assumptions=[-x for x in cl])
        if ok: raise RuntimeError(("Not RUP",checked,cl))
        chk.add_clause(cl)
        checked+=1
        if not cl: break
    assert not cl
    print("m, independently checked additions through empty clause, total seconds:",
          m,checked,round(time.monotonic()-start,1),flush=True)
'''
p=Path(tempfile.mkdtemp(prefix="marked-minimal-proof-"))
(p/"run.py").write_text(worker)
print("certificate directory:",p,flush=True)
for m,seconds in [(6,95),(7,180)]:
    try:
        subprocess.run([sys.executable,str(p/"run.py"),str(p),str(m)],
                       timeout=seconds,check=True)
    except subprocess.TimeoutExpired:
        print("m",m,"time limit on reduced model or proof check",flush=True)
```
