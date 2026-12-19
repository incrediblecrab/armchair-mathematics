```python
from itertools import combinations as C
from pathlib import Path
from threading import Timer
from time import monotonic
from hashlib import sha256
from math import comb
import tempfile, gzip
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

# Measure edits by vertices, not edges. With t exceptional interior
# vertices, any of 253-choose(23-t,2) interior edges may change.
# Both endpoints remain free, and the same CNF covers every a.
I = tuple(range(2,25))
V = tuple(range(1,26))
P = tuple(C(V,2))
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)
B0 = {p for k,p in enumerate(P) if not (seed>>k)&1}
bad = (8,15,17,18,20,22)
out = Path(tempfile.mkdtemp(prefix="ap6-vertex-edits-"))
begin = monotonic()

def neg(x):
    return not x if type(x) is bool else -x

class CNF:
    def __init__(self):
        self.n=0
        self.cl=[]
    def new(self):
        self.n+=1
        return self.n
    def add(self,*ls):
        s=set()
        for x in ls:
            if type(x) is bool:
                if x: return
            elif -x in s: return
            else: s.add(x)
        self.cl.append(sorted(s,key=lambda x:(abs(x),x)))
    def or2(self,x,y):
        if type(x) is bool: return True if x else y
        if type(y) is bool: return True if y else x
        if x==y: return x
        if x==-y: return True
        z=self.new()
        self.add(-x,z); self.add(-y,z); self.add(x,y,-z)
        return z
    def and2(self,x,y):
        return neg(self.or2(neg(x),neg(y)))

def build(t=None,holes=None):
    f=CNF()
    E={p: ((p in B0) if holes is not None and not holes.intersection(p)
           else f.new()) for p in C(I,2)}
    B=dict(E)
    s2=dict.fromkeys(I,False)
    s4=dict.fromkeys(I,False)
    for j in I:
        short=long=False
        for i in reversed(range(2,j)):
            v=E[i,j]
            f.add(neg(v),neg(long))
            q=f.and2(v,s2[i])
            r=f.and2(v,s4[i])
            w=f.and2(v,short)
            s2[i]=f.or2(s2[i],v)
            s4[i]=f.or2(s4[i],w)
            short=f.or2(short,q)
            long=f.or2(long,r)
        B[1,j]=neg(long)
    le={0:False,24:True}
    for j in range(1,24): le[j]=f.new()
    for j in range(1,25): f.add(neg(le[j-1]),le[j])
    B[1,25]=le[1]
    for j in I:
        B[j,25]=f.and2(le[j],f.or2(neg(le[j-1]),neg(s4[j])))
    for s in C(V,5): f.add(*(B[p] for p in C(s,2)))
    if t is not None:
        sel={i:f.new() for i in I}
        for (i,j),v in E.items():
            f.add(sel[i],sel[j],v if (i,j) in B0 else -v)
        f.add(*(sel[i] for i in bad))
        card=CardEnc.atmost(list(sel.values()),bound=t,top_id=f.n,
                            encoding=EncType.seqcounter)
        f.n=max(f.n,card.nv)
        f.cl.extend(card.clauses)
    return f,E,B,le

def literal_counts(blue):
    K=sum(all(p not in blue for p in C(s,2)) for s in C(V,5))
    A=sum(all(p in blue for p in ((x,f),(b,f),(b,e),(c,e),(c,d)))
          for x,b,c,d,e,f in C(V,6))
    return K,A

def canonical(inside,a):
    tails={(b,e) for b,c,d,e in C(I,4) if {(b,e),(c,e),(c,d)}<=inside}
    T={b for b,e in tails}
    return (inside|{(a,25)}|{(b,25) for b in I if b>a and b not in T}
            |{(1,j) for j in I if not any(e<j and (b,j) in inside for b,e in tails)})

def verify(cl,pr,deadline):
    with Minisat22() as s:
        dead=False
        for c in cl:
            if not s.add_clause(c,no_return=False):
                dead=True; break
        for n,line in enumerate(pr,1):
            if n%2048==0 and monotonic()>deadline: return "check timeout",n
            tok=line.split()
            if not tok or tok[0]=="d": continue
            assert tok[-1]=="0"
            c=list(map(int,tok[:-1]))
            if not dead and s.propagate(assumptions=[-x for x in c])[0]:
                return "not RUP",n
            if not c: return "checked",n
            if not dead: dead=not s.add_clause(c,no_return=False)
    return "missing empty clause",0

def trial(tag,seconds,t=None,holes=None):
    f,E,B,le=build(t,holes)
    phase=[v if p in B0 else -v for p,v in E.items() if type(v) is int]
    phase += [le[j] if j>=7 else -le[j] for j in range(1,24)]
    with Glucose4(bootstrap_with=f.cl,with_proof=True) as g:
        g.set_phases(phase)
        g.conf_budget(220000)
        tm=Timer(seconds,g.interrupt); tm.start()
        try: ans=g.solve_limited(expect_interrupt=True)
        finally: tm.cancel(); tm.join()
        print(tag,"variables",f.n,"clauses",len(f.cl),"status",ans,
              "conflicts",g.accum_stats()["conflicts"],flush=True)
        if ans is None: return "unknown"
        if ans is True:
            pos={x for x in g.get_model() if x>0}
            ev=lambda x:x if type(x) is bool else (abs(x) in pos)==(x>0)
            inside={p for p,v in E.items() if ev(v)}
            a=next(j for j in range(1,25) if ev(le[j]))
            blue=canonical(inside,a)
            assert blue=={p for p,v in B.items() if ev(v)}
            counts=literal_counts(blue)
            mask=hex(sum(1<<k for k,p in enumerate(P) if p not in blue))
            print("full witness: a",a,"red K5 / 53130 and blue AP6 / 177100",
                  counts,"red mask",mask,flush=True)
            assert counts==(0,0)
            (out/"witness.txt").write_text(mask+"\n")
            return "SAT"
        pr=g.get_proof()
    data=("\n".join(pr)+"\n").encode()
    with gzip.open(out/(tag+".rup.gz"),"wb",compresslevel=1) as w: w.write(data)
    with gzip.open(out/(tag+".cnf.gz"),"wt",compresslevel=1) as w:
        w.write(f"p cnf {f.n} {len(f.cl)}\n")
        for c in f.cl: w.write(" ".join(map(str,c))+" 0\n")
    state,step=verify(f.cl,pr,min(begin+271,monotonic()+42))
    print(tag,state,"step",step,"proof lines",len(pr),
          "sha256",sha256(data).hexdigest(),flush=True)
    return state

assert literal_counts(B0)==(0,1)
assert all(p in B0 for p in C(bad,2))
# First allow arbitrary editing at ALL SIX offending vertices at once.
# Then free the entire interval spanning the bad six-set in the sense
# of a cut: for the next tests, use contiguous sets of exceptional
# vertices so the frozen part remains an ordered induced subgraph.
best=0
found=False
for label,holes in [("bad-six",set(bad)),
                    ("bad-six-plus-boundary",{7,8,15,16,17,18,19,20,21,22}),
                    ("suffix-ten",set(range(15,25)))]:
    status=trial(label,17,holes=holes)
    print("specified exceptions",sorted(holes),"free interior edges",
          253-comb(23-len(holes),2),status,flush=True)
    if status=="SAT":
        found=True; break

if not found:
    for t,sec in [(1,9),(2,13),(3,21),(4,32),(5,40),(6,45),(7,45)]:
        if monotonic()-begin>219: break
        status=trial("vertex-radius-"+str(t),min(sec,max(1,244-(monotonic()-begin))),t=t)
        if status=="checked": best=t
        elif status=="SAT":
            found=True; break
        else: break
print("jointly certified vertex-edit radius",best,
      "number of choices at that radius",comb(23,best),
      "potentially editable interior edges per choice",253-comb(23-best,2),
      "full witness found",found,"proofs",out,flush=True)
```
