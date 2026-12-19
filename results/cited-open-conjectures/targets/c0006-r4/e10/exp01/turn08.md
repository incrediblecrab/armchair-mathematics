```python
from pathlib import Path
import tempfile, subprocess, sys

worker = r'''
from itertools import combinations
from functools import cache
from pathlib import Path
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
import time,sys
m=7;n=5*m+3;t=2*m+2
cap=[m]*5+[1]*3
P=IDPool(); ID=P.id
T=ID(("true",))
cnf=CNF();cnf.append([T])
def add(*xs):
    if T not in xs:
        cnf.append([x for x in xs if x!=-T])
def red(a,b):
    if 7 in (a,b):return min(a,b) in (3,5,6)
    return {a,b}!={5,6} and (a%5-b%5)%5 in (1,4)
def bits(s):return [a for a in range(8) if s>>a&1]
def mass(s):return sum(cap[a] for a in bits(s))
blue=[sum(1<<b for b in range(8) if not red(a,b)) for a in range(8)]
def common(s):
    v=255
    for a in bits(s):v&=blue[a]
    return v
rect=[(s,common(s)) for s in range(1,256)
      if common(common(s))==s and mass(s)>m and mass(common(s))>m]
Q=[s for s in range(1,256) if common(s)==s and mass(s)==t-1]
W=[[ID(("w",i,a)) for a in range(8)] for i in range(n)]
for row in W:
    add(*row)
    for x,y in combinations(row,2):add(-x,-y)
# u precedes v up to the type reflection (0 1)(2 4)(5 6).
for i in range(n):
    for j in range(i+1,n):add(-W[i][6],-W[j][5])
@cache
def inside(i,s):
    if s==0:return -T
    if s==255:return T
    if s.bit_count()==1:return W[i][bits(s)[0]]
    if s>127:return -inside(i,255^s)
    x=ID(("in",i,s))
    for a in range(8):add(-W[i][a],x if s>>a&1 else -x)
    return x
# count(s,k,h) means the first k positions contain >=h members of s.
@cache
def count(s,k,h):
    if h<=max(0,mass(s)-(n-k)):return T
    if h>min(k,mass(s)):return -T
    if s>127:return -count(255^s,k,k-h+1)
    return ID(("prefix",s,k,h))
masks=set(blue)|set(Q)|{s for r in rect for s in r}|{1<<a for a in range(8)}
for s in sorted({min(x,255^x) for x in masks}):
    for k in range(n):
        lit=inside(k,s)
        for h in range(1,mass(s)+1):
            u,v,z=count(s,k,h),count(s,k,h-1),count(s,k+1,h)
            add(-u,z);add(-v,-lit,z);add(-z,u,v);add(-z,u,lit)
            if h>1:add(-z,count(s,k+1,h-1))
for a,b in rect:
    for k in range(m+1,n-m):
        add(-count(a,k,m+1),count(b,k,mass(b)-m))

# Encode the total endpoint-slot shortage without the large cut-state DAG.
loss=[]
for k in range(n):
    for side,c in enumerate((min(m,k,n-k),min(m,k,n-1-k))):
        for d in range(1,c+1):
            z=ID(("loss",k,side,d));loss.append(z)
            for a,s in enumerate(blue):
                # If W[k]=a, all blue neighbours strictly to its right number
                # mass(s)-1-count(s,k); a belongs to its own blue mask.
                shortage=(-count(s,k,c-d+1) if not side
                          else count(s,k,mass(s)-c+d-1))
                add(-W[k][a],-shortage,z)
slack=5*m*m+5*m+2-(n-2*m)*(n-2*m-1)//2
assert slack==6
cnf.extend(CardEnc.atmost(loss,bound=slack,vpool=P,encoding=EncType.seqcounter).clauses)

# Project each full blue clique plus one outside vertex onto its sorted
# positions. A red neighbour at one of the outsider's AP neighbours is required.
for q in Q:
    ins=bits(q); outs=bits(255^q)
    for k in range(n):
        for g in range(max(0,mass(q)-(n-k)),min(k,mass(q))+1):
            notg=[-count(q,k,g),count(q,k,g+1)]
            for a in outs:
                def blocker(j):return ID(("block",q,j,a))
                if g<mass(q):
                    for b in ins:
                        add(*notg,-W[k][b],blocker(g) if red(a,b) else -blocker(g))
                seq=[z for j in range(t//2) for z in (j,t-1-j)]
                h=seq.index(g); adj=seq[max(0,h-1):h]+seq[h+1:h+2]
                add(*notg,-W[k][a],*(blocker(j-(j>g)) for j in adj))

# Exact path constraints with prefix-clique lower bounds on both scan ranks.
row={};col={}
def E(i,j,h):return T if h==0 else row.get((i,j,h),-T)
def O(i,j,h):return col.get((i,j,h),-T)
for i in range(n):
    for j in reversed(range(i+1,n)):
        b=ID(("blue",i,j))
        for a,s in enumerate(blue):
            add(-W[i][a],-inside(j,s),b);add(-W[i][a],inside(j,s),-b)
        for h in range(1,min(m,i,n-j)+1):
            z=ID(("row",i,j,h));row[i,j,h]=z
            add(-E(i,j+1,h),z);add(-O(i-1,j,h-1),-b,z)
            add(-z,E(i,j,h-1))
            for q in Q:
                # A path of 2h edges can end on this row using h clique
                # members before i and h clique members at or beyond j.
                add(-inside(i,q),-count(q,i,h),count(q,j,mass(q)-h+1),z)
        for h in range(min(m,i,n-1-j)+1):
            z=ID(("col",i,j,h)) if h<m else -T
            if h<m:col[i,j,h]=z
            add(-O(i-1,j,h),z);add(-E(i,j+1,h),-b,z)
            if h:add(-z,O(i,j,h-1))
            for q in Q:
                # A path of 2h+1 edges ending on column j needs h+1
                # clique members at or before i and h strictly beyond j.
                add(-inside(j,q),-count(q,i+1,h+1),count(q,j+1,mass(q)-h+1),z)

folder=Path(sys.argv[1])
cnf.to_file(str(folder/"model.cnf"))
(folder/"w.txt").write_text(repr(W))
print("m7 compact model; rectangles, cliques, vars, clauses, slack:",
      len(rect),len(Q),P.top,len(cnf.clauses),slack,flush=True)
'''
runner=r'''
from pathlib import Path
from ast import literal_eval
from itertools import combinations
from functools import cache
from pysat.solvers import Solver
from pysat.formula import CNF
import sys,time
p=Path(sys.argv[1]);cnf=CNF(from_file=str(p/"model.cnf"))
W=literal_eval((p/"w.txt").read_text())
m=7;n=38;t=16
solver=Solver(name="cadical195",bootstrap_with=cnf.clauses)
# Persist a partition by the first letter. Each finished negative case can
# be discarded permanently even if the outer run times out.
cases=sorted(range(8),key=lambda a:(a not in (7,5,6,3),a))
for a in cases:
    if (p/("unsat%d"%a)).exists():continue
    solver.conf_budget(180000)
    st=time.monotonic();ans=solver.solve_limited(assumptions=[W[0][a]])
    print("first type, result, seconds, cumulative conflicts:",a,ans,
          round(time.monotonic()-st,1),solver.accum_stats()["conflicts"],flush=True)
    if ans is False:
        (p/("unsat%d"%a)).write_text("UNSAT\n");solver.add_clause([-W[0][a]])
    if ans:
        model=set(solver.get_model())
        w=[next(a for a in range(8) if row[a] in model) for row in W]
        def red(a,b):
            if 7 in (a,b):return min(a,b) in (3,5,6)
            return {a,b}!={5,6} and (a%5-b%5)%5 in (1,4)
        @cache
        def tail(lo,hi,a,left,k):
            if not k:return 1
            if hi-lo+1<k:return 0
            if left:return sum(tail(i+1,hi,w[i],False,k-1)
                               for i in range(lo,hi-k+2) if not red(a,w[i]))
            return sum(tail(lo,i-1,w[i],True,k-1)
                       for i in range(lo+k-1,hi+1) if not red(a,w[i]))
        paths=sum(tail(i+1,n-1,w[i],False,t-1) for i in range(n-t+1))
        tri=sum(red(a,b) and red(b,c) and red(a,c) for a,b,c in combinations(w,3))
        edges=sum(red(a,b) for a,b in combinations(w,2))
        print("word, red edges, triangles, target AP:",''.join(map(str,w)),edges,tri,paths,flush=True)
        assert [w.count(i) for i in range(8)]==[7]*5+[1]*3 and (edges,tri,paths)==(282,0,0)
        break
'''
p=Path(tempfile.mkdtemp(prefix="marked-compact-m7-"))
print("persistent model directory:",p,flush=True)
(p/"build.py").write_text(worker);(p/"solve.py").write_text(runner)
subprocess.run([sys.executable,str(p/"build.py"),str(p)],check=True,timeout=50)
try:
    subprocess.run([sys.executable,str(p/"solve.py"),str(p)],check=True,timeout=235)
except subprocess.TimeoutExpired:
    print("Partition search time limit; completed cases retained.",flush=True)
```
