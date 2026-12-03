```python
from pathlib import Path
from collections import Counter
import json, runpy, time

module = Path("d10_patch_search.py")
if not module.is_file():
    module.write_text(r'''
from itertools import combinations, product
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def signatures():
    return sorted(((b,j,y,u) for b in range(2,9) for j in range(1,8)
                   for y in range(1,8) for u in range(7) if b+j+y+u<=10),
                  key=lambda s:(sum(s),s))

def bits(m):
    while m:
        k=m & -m
        yield k.bit_length()-1
        m-=k

def paths6(A,limit=None):
    out=[]
    def visit(path,available):
        for z in bits(A[path[-1]] & available):
            if len(path)==5:
                if path[0]<z:
                    out.append(path+(z,))
                    if limit and len(out)>=limit: return True
            elif visit(path+(z,),available & ~A[path[-1]] & ~(1<<z)): return True
        return False
    for z in range(len(A)):
        if visit((z,),((1<<len(A))-1) ^ (1<<z)): break
    return out

class Patch:
    def fresh(self):
        self.top+=1
        return self.top
    def add(self,*lits):
        if 1 in lits: return
        c=set(lits)-{-1}
        if not any(-a in c for a in c): self.s.add_clause(sorted(c))
    def __init__(self,sig):
        b,j,y,u=sig
        v,x,i,r=range(4)
        self.n=n=4+sum(sig)
        B,J,Y,U=[list(range(a,a+k)) for a,k in zip((4,4+b,4+b+j,4+b+j+y),sig)]
        self.groups=B,J,Y,U
        self.s=Solver(name="g4")
        self.s.add_clause([1])
        self.top=1
        self.E=E=[[0]*n for _ in range(n)]
        def fix(p,q,val): E[p][q]=E[q][p]=1 if val else -1
        for p in range(n): fix(p,p,False)
        for p,q in combinations(range(4),2): fix(p,q,(p,q) in [(v,x),(x,i)])
        for p in range(4,n):
            fix(r,p,True)
            fix(v,p,p in Y)
            if p not in Y: fix(x,p,p in J)
            if p in B+U: fix(i,p,p in B)
        for p,q in product(B,U): fix(p,q,True)
        for p in (x,i,B[0]): fix(p,Y[0],False)
        for p,q in combinations(range(n),2):
            if not E[p][q]: E[p][q]=E[q][p]=self.fresh()
        for row in E:
            vs=[e for e in row if e>1]
            cap=10-row.count(1)
            if cap<0: self.add()
            elif len(vs)>cap:
                cn=CardEnc.atmost(vs,bound=cap,top_id=self.top,encoding=EncType.seqcounter)
                self.top=max(cn.nv,self.top)
                for c in cn.clauses: self.s.add_clause(c)
        for group in (B[1:],J,Y[1:],U):
            for p,q in combinations(group,2):
                pre=1
                for z in range(n):
                    if z in (p,q) or E[p][z]==E[q][z]: continue
                    a,h=E[p][z],E[q][z]
                    self.add(-pre,-a,h)
                    nxt=self.fresh()
                    self.add(-pre,a,h,nxt)
                    self.add(-pre,-a,-h,nxt)
                    pre=nxt
        cyc=(v,x,i,B[0],r,Y[0])
        for z in set(range(n))-set(cyc):
            for k in range(6):
                for ones in ({k},{k,(k+1)%6}):
                    self.add(*(-E[z][p] if h in ones else E[z][p]
                               for h,p in enumerate(cyc)))
        def move(p,q): return 1 if p==q else E[p][q]
        Z={}
        for d in product(*(tuple(q for q in range(n) if move(p,q)!=-1)
                           for p in (v,x,i))):
            D=tuple(sorted(set(d)))
            if D not in Z:
                Z[D]=[]
                for w in range(r,n):
                    near=[move(p,w) for p in D]
                    if 1 in near: continue
                    if all(e==-1 for e in near):
                        Z[D]=[1];break
                    g=self.fresh()
                    for e in near: self.add(-g,-e)
                    Z[D].append(g)
            self.add(*(-move(p,q) for p,q in enumerate(d)),*Z[D])
        self.rounds=self.cuts=0
    def next(self):
        E=self.E
        while self.s.solve():
            self.rounds+=1
            model={e for e in self.s.get_model() if e>0}
            A=[sum(1<<j for j,e in enumerate(row) if e in model) for row in E]
            pp=paths6(A,128)
            if not pp: return A
            for p in pp:
                self.cuts+=1
                self.add(*(-E[z][w] if t==h+1 else E[z][w]
                           for h,z in enumerate(p) for t,w in enumerate(p) if h<t))
        return None
    def close(self): self.s.delete()
''')

ns = runpy.run_path(str(module))
Patch, signatures, paths6 = (ns[k] for k in ("Patch", "signatures", "paths6"))
S = signatures()
assert len(S) == 210 and sum(sum(s) < 10 for s in S) == 126
C = [(1 << ((k+1)%6)) | (1 << ((k-1)%6)) for k in range(6)]
bad = [m for m in range(64)
       if paths6([a | (((m >> k) & 1) << 6) for k,a in enumerate(C)] + [m])]
assert len(bad) == 12
print("Forbidden cycle rows:", bad, flush=True)

checkpoint = Path("d10_first_survey.json")
R = json.loads(checkpoint.read_text()) if checkpoint.exists() else []
assert [tuple(t[0]) for t in R] == S[:len(R)]
start = time.monotonic()
for s in S[len(R):]:
    p = Patch(s)
    try:
        A = p.next()
        R.append([s,A,p.rounds,p.cuts])
    finally:
        p.close()
    checkpoint.write_text(json.dumps(R))
    if A is not None or len(R)%30 == 0:
        print("completed",len(R),"signature",s,"SAT" if A is not None else "UNSAT",
              "seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start > 235:
        break
print("By (deg(r), has patch):",sorted(Counter((sum(s),A is not None) for s,A,_,_ in R).items()))
print("Models:",sum(t[2] for t in R),"path cuts:",sum(t[3] for t in R))
print("SAT signatures:",[s for s,A,_,_ in R if A is not None])
print("First witness:",next(((s,A) for s,A,_,_ in R if A is not None),None))
```
