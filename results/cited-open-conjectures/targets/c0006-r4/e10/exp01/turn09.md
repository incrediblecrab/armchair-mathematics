```python
from pathlib import Path
from itertools import combinations
from functools import cache
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
import tempfile, subprocess, sys

m, n, t = 7, 38, 16
cap = [m]*5 + [1]*3
p = Path(tempfile.mkdtemp(prefix="marked-rank-slots-"))
P, cnf = IDPool(), CNF()
ID = P.id
T = ID(("constant",))
cnf.append([T])
def add(*xs):
    if T not in xs:
        cnf.append([x for x in xs if x != -T])
def red(a,b):
    if 7 in (a,b): return min(a,b) in (3,5,6)
    return {a,b} != {5,6} and (a%5-b%5)%5 in (1,4)
def bits(s): return [a for a in range(8) if s>>a&1]
@cache
def mass(s): return sum(cap[a] for a in bits(s))
blue = [sum(1<<b for b in range(8) if not red(a,b)) for a in range(8)]
def common(s):
    v=255
    for a in bits(s): v &= blue[a]
    return v
Q=[s for s in range(1,256) if common(s)==s and mass(s)==t-1]
rect=[(s,common(s)) for s in range(1,256)
      if common(common(s))==s and min(mass(s),mass(common(s)))>m]
W=[[ID(("w",i,a)) for a in range(8)] for i in range(n)]
for row in W:
    add(*row)
    for x,y in combinations(row,2): add(-x,-y)
for a in range(8):
    cnf.extend(CardEnc.equals([row[a] for row in W],bound=cap[a],vpool=P,
                              encoding=EncType.seqcounter).clauses)
for i in range(n):
    for j in range(i+1,n): add(-W[i][6],-W[j][5])

@cache
def inside(i,s):
    if not s: return -T
    if s==255: return T
    if s.bit_count()==1: return W[i][bits(s)[0]]
    if s>127: return -inside(i,255^s)
    v=ID(("in",i,s))
    for a in range(8): add(-W[i][a],v if s>>a&1 else -v)
    return v
@cache
def count(s,k,h):
    if h<=max(0,mass(s)+k-n): return T
    if h>min(k,mass(s)): return -T
    if s>127: return -count(255^s,k,k-h+1)
    return ID(("prefix",s,k,h))
def recur(z,old,v,edge):
    # z <=> old or (v and edge)
    add(-old,z); add(-v,-edge,z); add(-z,old,v); add(-z,old,edge)
masks=set(Q)|set(blue)|{s for ab in rect for s in ab}
for s in sorted({min(x,255^x) for x in masks}):
    for k in range(n):
        lit=inside(k,s)
        for h in range(1,mass(s)+2):
            z=count(s,k+1,h)
            recur(z,count(s,k,h),count(s,k,h-1),lit)
            if h>1: add(-z,count(s,k+1,h-1))
for a,b in rect:
    for k in range(m+1,n-m):
        add(-count(a,k,m+1),count(b,k,mass(b)-m))

seq=[v for j in range(t//2) for v in (j,t-1-j)]
for q in Q:
    for k in range(n):
        for g in range(max(0,mass(q)+k-n),min(k,mass(q))+1):
            ng=(-count(q,k,g),count(q,k,g+1))
            h=seq.index(g); adj=seq[max(0,h-1):h]+seq[h+1:h+2]
            for a in bits(255^q):
                def blocker(j): return ID(("block",q,j,a))
                if g<mass(q):
                    for b in bits(q):
                        add(*ng,-W[k][b],blocker(g) if red(a,b) else -blocker(g))
                add(*ng,-W[k][a],*(blocker(j-int(j>g)) for j in adj))

# U_h is the running maximum reaching 2h edges on a row.
# V_h is the running maximum reaching 2h-1 edges on a column.
U,V={},{}
def R(i,j,h): return T if h==0 else U.get((i,j,h),-T)
def C(i,j,h): return V.get((i,j,h),-T)
def hole(i,side,h): return ID(("hole",i,side,h))
for i in range(n):
    for j in reversed(range(i+1,n)):
        b=ID(("edge",i,j))
        for a,s in enumerate(blue):
            add(-W[i][a],-inside(j,s),b); add(-W[i][a],inside(j,s),-b)
        for h in range(1,min(m,i,n-j)+1):
            z=ID(("row",i,j,h)); U[i,j,h]=z
            recur(z,R(i,j+1,h),C(i-1,j,h),b)
            add(-z,R(i,j,h-1))
            if h>=2: add(R(i,j+1,h-1),-z,hole(i,0,h-1))
            for q in Q:
                add(-inside(i,q),-count(q,i,h),count(q,j,mass(q)-h+1),z)
        for h in range(1,min(m+1,i+1,n-j)+1):
            z=ID(("col",i,j,h)) if h<=m else -T
            if h<=m: V[i,j,h]=z
            recur(z,C(i-1,j,h),R(i,j+1,h-1),b)
            if h>=2:
                add(-z,C(i,j,h-1))
                add(C(i-1,j,h-1),-z,hole(j,1,h-1))
            for q in Q:
                add(-inside(j,q),-count(q,i+1,h),count(q,j+1,mass(q)-h+2),z)

# A jump over a rank, or failure to reach it at the end, wastes its slot.
# There are exactly six more available endpoint/rank slots than blue edges.
# Each blue edge strictly increases exactly one of its two running maxima.
loss=[]
for i in range(n):
    for side,c in enumerate((min(m,i,n-1-i),min(m,i,n-i))):
        hs=[hole(i,side,h) for h in range(1,c+1)]
        for h,v in enumerate(hs,1):
            add(R(i,i+1,h) if side==0 else C(i-1,i,h),v)
        # Couple missing slots to the independent degree-shortage bound.
        # sl[d] means at least d slots are missing at this endpoint.
        prev=[T]+[-T]*c
        for k,x in enumerate(hs,1):
            nxt=[T]+[ID(("subtotal",i,side,k,d)) for d in range(1,k+1)]+[-T]*(c-k)
            for d in range(1,k+1): recur(nxt[d],prev[d],prev[d-1],x)
            prev=nxt
        loss.extend(prev[1:])
        for d in range(1,c+1):
            for a,s in enumerate(blue):
                shortage=(count(s,i,mass(s)-c+d-1) if side==0
                          else -count(s,i,c-d+1))
                add(-W[i][a],-shortage,prev[d])
slack=len(loss)-(n*(n-1)//2-282)
assert slack==6
cnf.extend(CardEnc.atmost(loss,bound=slack,vpool=P,encoding=EncType.seqcounter).clauses)
cnf.to_file(str(p/"full.cnf"))
(p/"w.txt").write_text(repr(W))
print("directory, variables, clauses, slots, blue edges, slack:",
      p,P.top,len(cnf.clauses),len(loss),n*(n-1)//2-282,slack,flush=True)

runner=r'''
from pathlib import Path
from ast import literal_eval
from itertools import combinations
from functools import cache
from pysat.formula import CNF
from pysat.solvers import Solver
import time,sys
p=Path(sys.argv[1]); W=literal_eval((p/"w.txt").read_text())
s=Solver(name="cadical195",bootstrap_with=CNF(from_file=str(p/"full.cnf")).clauses)
def check():
    model=set(s.get_model())
    w=[next(a for a in range(8) if row[a] in model) for row in W]
    def red(a,b):
        if 7 in (a,b): return min(a,b) in (3,5,6)
        return {a,b}!={5,6} and (a%5-b%5)%5 in (1,4)
    @cache
    def tail(lo,hi,prev,left,k):
        if k==0:return 1
        if hi-lo+1<k:return 0
        if left:return sum(tail(i+1,hi,w[i],False,k-1)
                           for i in range(lo,hi-k+2) if not red(prev,w[i]))
        return sum(tail(lo,i-1,w[i],True,k-1) for i in range(lo+k-1,hi+1)
                   if not red(prev,w[i]))
    ap=sum(tail(i+1,37,w[i],False,15) for i in range(23))
    tr=sum(red(a,b) and red(b,c) and red(a,c) for a,b,c in combinations(w,3))
    ed=sum(red(a,b) for a,b in combinations(w,2))
    print("word, red edges, triangles, AP16:",''.join(map(str,w)),ed,tr,ap,flush=True)
    assert [w.count(i) for i in range(8)]==[7]*5+[1]*3 and (ed,tr,ap)==(282,0,0)
cases=[5,3,0,1,7,2,4,6]
for budget in (100000,250000,500000,1500000):
    for a in cases[:]:
        s.conf_budget(budget); start=time.monotonic()
        ans=s.solve_limited(assumptions=[W[0][a]])
        print("first type, budget, result, seconds, total conflicts:",a,budget,ans,
              round(time.monotonic()-start,1),s.accum_stats()["conflicts"],flush=True)
        if ans:check();sys.exit()
        if ans is False:
            cases.remove(a);s.add_clause([-W[0][a]])
            (p/("unsat%d"%a)).write_text("UNSAT\n")
    if not cases:break
print("unresolved first types:",cases,flush=True)
'''
(p/"run.py").write_text(runner)
try:
    subprocess.run([sys.executable,str(p/"run.py"),str(p)],timeout=265,check=True)
except subprocess.TimeoutExpired:
    print("Time limit; completed first types for this exact-rank model:",
          sorted(x.name for x in p.glob("unsat*")),flush=True)
```
