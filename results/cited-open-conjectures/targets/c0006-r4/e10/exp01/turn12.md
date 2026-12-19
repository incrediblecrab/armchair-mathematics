```python
from pathlib import Path
import tempfile, subprocess, sys

worker = r'''
from itertools import combinations
from functools import cache
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver
import hashlib, sys, time

m=int(sys.argv[1]); n=5*m+3; t=2*m+2
cap=[m]*5+[1]*3
P=IDPool(); ID=P.id
F=CNF(); T=ID(("true",)); F.append([T])
def add(*xs):
    if T not in xs: F.append([v for v in xs if v!=-T])
def gate(z,u,v,b):
    # z iff u or (v and b).
    add(-u,z); add(-v,-b,z); add(-z,u,v); add(-z,u,b)
def red(a,b):
    if 7 in (a,b): return min(a,b) in (3,5,6)
    return {a,b}!={5,6} and (a%5-b%5)%5 in (1,4)
def bits(s): return [a for a in range(8) if s>>a&1]
@cache
def mass(s): return sum(cap[a] for a in bits(s))
blue=[sum(1<<b for b in range(8) if not red(a,b)) for a in range(8)]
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
    F.extend(CardEnc.equals([row[a] for row in W],bound=cap[a],vpool=P,
                            encoding=EncType.seqcounter).clauses)
# Apply the type reflection if needed so that u precedes v.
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
masks=set(Q)|set(blue)|{s for ab in rect for s in ab}
for s in sorted({min(x,255^x) for x in masks}):
    for k in range(n):
        lit=inside(k,s)
        for h in range(1,mass(s)+2):
            z=count(s,k+1,h)
            gate(z,count(s,k,h),count(s,k,h-1),lit)
            if h>1: add(-z,count(s,k+1,h-1))
for a,b in rect:
    for k in range(m+1,n-m):
        add(-count(a,k,m+1),count(b,k,mass(b)-m))

seq=[v for j in range(t//2) for v in (j,t-1-j)]
for q in Q:
    for k in range(n):
        for g in range(max(0,mass(q)+k-n),min(k,mass(q))+1):
            ng=(-count(q,k,g),count(q,k,g+1))
            j=seq.index(g); adj=seq[max(0,j-1):j]+seq[j+1:j+2]
            for a in bits(255^q):
                def blocker(h): return ID(("block",q,h,a))
                if g<mass(q):
                    for b in bits(q):
                        add(*ng,-W[k][b],blocker(g) if red(a,b) else -blocker(g))
                add(*ng,-W[k][a],*(blocker(h-int(h>g)) for h in adj))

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
            gate(z,R(i,j+1,h),C(i-1,j,h),b)
            add(-z,R(i,j,h-1))
            if h>1: add(R(i,j+1,h-1),-z,hole(i,0,h-1))
            for q in Q:
                add(-inside(i,q),-count(q,i,h),count(q,j,mass(q)-h+1),z)
        for h in range(1,min(m+1,i+1,n-j)+1):
            z=ID(("col",i,j,h)) if h<=m else -T
            if h<=m: V[i,j,h]=z
            gate(z,C(i-1,j,h),R(i,j+1,h-1),b)
            if h>1:
                add(-z,C(i,j,h-1))
                add(C(i-1,j,h-1),-z,hole(j,1,h-1))
            for q in Q:
                add(-inside(j,q),-count(q,i+1,h),count(q,j+1,mass(q)-h+2),z)

loss=[]
for i in range(n):
    for side,c in enumerate((min(m,i,n-1-i),min(m,i,n-i))):
        hs=[hole(i,side,h) for h in range(1,c+1)]
        for h,v in enumerate(hs,1):
            add(R(i,i+1,h) if side==0 else C(i-1,i,h),v)
        prev=[T]+[-T]*c
        for k,x in enumerate(hs,1):
            nxt=[T]+[ID(("subtotal",i,side,k,d)) for d in range(1,k+1)]+[-T]*(c-k)
            for d in range(1,k+1): gate(nxt[d],prev[d],prev[d-1],x)
            prev=nxt
        loss.extend(prev[1:])
        for d in range(1,c+1):
            for a,s in enumerate(blue):
                shortage=(count(s,i,mass(s)-c+d-1) if side==0
                          else -count(s,i,c-d+1))
                add(-W[i][a],-shortage,prev[d])
vertices=[a for a in range(8) for _ in range(cap[a])]
re=sum(red(a,b) for a,b in combinations(vertices,2))
tri=sum(red(a,b) and red(b,c) and red(a,c) for a,b,c in combinations(vertices,3))
be=n*(n-1)//2-re
slack=len(loss)-be
assert (re,tri,slack)==(5*m*m+5*m+2,0,{6:2,7:6}[m])
F.extend(CardEnc.atmost(loss,bound=slack,vpool=P,encoding=EncType.seqcounter).clauses)
f=Path(sys.argv[2])/f"m{m}.cnf"; F.to_file(str(f))
def sha(b): return hashlib.sha256(b).hexdigest()
print("m, red edges, triangles, blue edges, slots, CNF vars/clauses, SHA256:",
      m,re,tri,be,len(loss),P.top,len(F.clauses),sha(f.read_bytes()),flush=True)
start=time.monotonic()
for name in ("cadical195","g4"):
    with Solver(name=name,bootstrap_with=F.clauses,with_proof=True) as sol:
        ans=sol.solve()
        print("m, solver, satisfiable, conflicts, seconds:",m,name,ans,
              sol.accum_stats()["conflicts"],round(time.monotonic()-start,1),flush=True)
        if ans:
            model=set(sol.get_model())
            w=[next(a for a in range(8) if row[a] in model) for row in W]
            @cache
            def ways(lo,hi,prev,left,k):
                if not k:return 1
                if hi-lo+1<k:return 0
                if left:return sum(ways(i+1,hi,w[i],False,k-1)
                                   for i in range(lo,hi-k+2) if not red(prev,w[i]))
                return sum(ways(lo,i-1,w[i],True,k-1)
                           for i in range(lo+k-1,hi+1) if not red(prev,w[i]))
            paths=sum(ways(i+1,n-1,w[i],False,t-1) for i in range(n-t+1))
            print("word, blue target count:",''.join(map(str,w)),paths,flush=True)
            assert [w.count(a) for a in range(8)]==cap and paths==0
            sys.exit()
        proof=sol.get_proof() or []
    if not proof or proof[-1].strip()!="0": proof.append("0")
    raw=("\n".join(proof)+"\n").encode()
    print("m, solver, trace lines, bytes, SHA256:",m,name,len(proof),len(raw),sha(raw),flush=True)
    (f.parent/f"m{m}-{name}.drat").write_bytes(raw)
    del raw
    with Solver(name="m22",bootstrap_with=F.clauses) as chk:
        checked=0; done=False
        for line in proof:
            if line.startswith("d "): continue
            vs=list(map(int,line.split())); assert vs[-1]==0
            cl=vs[:-1]
            ok,_=chk.propagate(assumptions=[-x for x in cl])
            if ok:
                print("first addition not RUP:",checked+1,cl[:15],flush=True); break
            chk.add_clause(cl); checked+=1
            if not cl: done=True; break
        print("m, independently checked additions, reached empty clause:",
              m,checked,done,flush=True)
    if done: break
'''
with tempfile.TemporaryDirectory(prefix="marked-selfcontained-") as td:
    script=Path(td)/"test.py"; script.write_text(worker)
    for m,secs in [(6,95),(7,185)]:
        try:
            subprocess.run([sys.executable,str(script),str(m),td],check=True,timeout=secs)
        except subprocess.TimeoutExpired:
            print("m",m,"time limit; only printed checks completed",flush=True)
```
