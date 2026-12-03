```python
from itertools import combinations as C
from pathlib import Path
from threading import Timer
from time import monotonic
from hashlib import sha256
import gzip, tempfile
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# Search all 24 canonical endpoint cases together. Measure distance ONLY
# on the 253 interior edges: neither endpoint is frozen to the near miss.
I = tuple(range(2,25))
V = tuple(range(1,26))
pairs = tuple(C(V,2))
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
seedB = {p for k,p in enumerate(pairs) if not (seed>>k)&1}
out = Path(tempfile.mkdtemp(prefix="endpoint-distance-"))

class Circuit:
    def __init__(self):
        self.cl = []
        self.bits = [False]
    def var(self, value):
        self.bits.append(bool(value))
        return len(self.bits)-1
    def val(self,x):
        if type(x) is bool: return x
        return self.bits[abs(x)] == (x>0)
    def neg(self,x):
        return not x if type(x) is bool else -x
    def add(self,*lits):
        s=set()
        for x in lits:
            if type(x) is bool:
                if x: return
            elif -x in s: return
            else: s.add(x)
        self.cl.append(sorted(s,key=lambda x:(abs(x),x)))
    def Or(self,x,y):
        if type(x) is bool: return True if x else y
        if type(y) is bool: return True if y else x
        if x==y: return x
        if x==-y: return True
        z=self.var(self.val(x) or self.val(y))
        self.add(-x,z); self.add(-y,z); self.add(x,y,-z)
        return z
    def And(self,x,y):
        return self.neg(self.Or(self.neg(x),self.neg(y)))

F=Circuit()
E={p:F.var(p in seedB) for p in C(I,2)}
blue=dict(E)
s2=dict.fromkeys(I,False)
s4=dict.fromkeys(I,False)
for j in I:
    tail2=tail4=False
    for i in reversed(range(2,j)):
        v=E[i,j]
        F.add(-v,F.neg(tail4))
        w2=F.And(v,s2[i])
        w4=F.And(v,s4[i])
        start4=F.And(v,tail2)
        s2[i]=F.Or(s2[i],v)
        s4[i]=F.Or(s4[i],start4)
        tail2=F.Or(tail2,w2)
        tail4=F.Or(tail4,w4)
    blue[1,j]=F.neg(tail4)

# Threshold[j] == (a<=j); monotonicity and threshold[24]=true give
# exactly the 24 possible first blue neighbours, including a=1.
threshold={0:False,24:True}
for j in range(1,24):
    threshold[j]=F.var(j>=7)
for j in range(1,25):
    F.add(F.neg(threshold[j-1]),threshold[j])
blue[1,25]=threshold[1]
for j in I:
    blue[j,25]=F.And(threshold[j],F.Or(F.neg(threshold[j-1]),F.neg(s4[j])))
for s in C(V,5):
    F.add(*(blue[p] for p in C(s,2)))
base=F.cl
nv=len(F.bits)-1
dist=[-v if p in seedB else v for p,v in E.items()]
phase=[i if F.bits[i] else -i for i in range(1,nv+1)]

def count(B):
    r=sum(all(p not in B for p in C(s,2)) for s in C(V,5))
    aps=[s for s in C(V,6) if all(p in B for p in
          ((s[0],s[5]),(s[1],s[5]),(s[1],s[4]),(s[2],s[4]),(s[2],s[3])))]
    return r,aps

def canonical(B,a):
    B=set(B)
    tails={(b,e) for b,c,d,e in C(I,4) if {(b,e),(c,e),(c,d)}<=B}
    left={(1,j) for j in I if not any(e<j and (b,j) in B for b,e in tails)}
    starts={b for b,e in tails}
    return B|left|{(a,25)}|{(j,25) for j in I if j>a and j not in starts}

B0=canonical(seedB & E.keys(),7)
assert B0=={p for p,v in blue.items() if F.val(v)}
print("seed canonical a=7: red K5 count and full AP6 list",count(B0),
      "base variables",nv,"clauses",len(base),flush=True)

def check(cl,pr,deadline):
    with Minisat22() as s:
        dead=False
        for c in cl:
            if not s.add_clause(c,no_return=False):
                dead=True
                break
        for line_no,line in enumerate(pr,1):
            if line_no%1024==0 and monotonic()>deadline: return "verification timeout",line_no
            t=line.split()
            if not t or t[0]=="d": continue
            assert t[-1]=="0"
            c=list(map(int,t[:-1]))
            if not dead and s.propagate(assumptions=[-x for x in c])[0]:
                return "non-RUP",line_no
            if not c: return "checked",line_no
            if not dead: dead=not s.add_clause(c,no_return=False)
    return "no empty clause",0

begin=monotonic()
certified=-1
def run(radius,seconds):
    extra=CardEnc.atmost(lits=dist,bound=radius,top_id=nv,
                          encoding=EncType.seqcounter).clauses if radius is not None else []
    cl=base+extra
    with Glucose4(bootstrap_with=cl,with_proof=True) as g:
        g.set_phases(phase)
        tm=Timer(seconds,g.interrupt)
        tm.start()
        try: ans=g.solve_limited(expect_interrupt=True)
        finally: tm.cancel(); tm.join()
        print("radius",radius,"status",ans,"conflicts",g.accum_stats()["conflicts"],flush=True)
        if ans is True:
            pos={x for x in g.get_model() if x>0}
            ev=lambda x: x if type(x) is bool else (abs(x) in pos)==(x>0)
            a=next(j for j in range(1,25) if ev(threshold[j]))
            inside={p for p,v in E.items() if ev(v)}
            B=canonical(inside,a)
            assert B=={p for p,v in blue.items() if ev(v)}
            r,aps=count(B)
            actual=len(inside^(seedB&E.keys()))
            mask=hex(sum(1<<k for k,p in enumerate(pairs) if p not in B))
            print("full certificate: a",a,"interior distance",actual,"red K5",r,
                  "blue AP6",len(aps),"red mask",mask,flush=True)
            assert r==0 and not aps and (radius is None or actual<=radius)
            (out/"witness.txt").write_text(mask+"\n")
            return "SAT"
        if ans is None: return "unknown"
        pr=g.get_proof()
    tag="all" if radius is None else str(radius)
    data=("\n".join(pr)+"\n").encode()
    with gzip.open(out/(tag+".drat.gz"),"wb") as w: w.write(data)
    with gzip.open(out/(tag+".cnf.gz"),"wt") as w:
        w.write("p cnf %d %d\n"%(max(abs(x) for c in cl for x in c),len(cl)))
        for c in cl: w.write(" ".join(map(str,c))+" 0\n")
    state,step=check(cl,pr,min(begin+265,monotonic()+34))
    print("radius",radius,"proof",state,"step",step,"lines",len(pr),
          "sha256",sha256(data).hexdigest(),flush=True)
    return state

# If a wide radius times out, spend the remaining certification budget
# narrowing the last interval rather than reporting the timeout as UNSAT.
unknown_at=None
found=False
for r,sec in ((2,9),(4,12),(6,16),(8,20),(12,26),(18,28),(28,30),(45,32)):
    if monotonic()-begin>205: break
    ans=run(r,sec)
    if ans=="SAT":
        found=True;break
    if ans=="checked": certified=r
    else:
        unknown_at=r
        break
if not found and unknown_at is not None:
    for r in range(certified+1,unknown_at):
        if monotonic()-begin>207: break
        ans=run(r,19)
        if ans=="SAT":
            found=True;break
        if ans!="checked": break
        certified=r
if not found:
    left=int(252-(monotonic()-begin))
    if left>=10:
        unrestricted=run(None,min(left,70))
        print("unrestricted joint result",unrestricted,flush=True)
print("independently excluded all 24 endpoint cases through interior radius",
      certified,"proof files",out,flush=True)
```
