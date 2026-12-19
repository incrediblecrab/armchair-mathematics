```python
from pathlib import Path
import sys
work = Path("/tmp/lr8_delayed_33343_kl")
sys.path.insert(0,str(work))
mod = r'''
import ctypes as C, ctypes.util, re, pickle
from pathlib import Path
from itertools import combinations
from lr import tableaux, flag
horn=pickle.loads(Path(__file__).with_name("horn.pkl").read_bytes())

z=C.CDLL(ctypes.util.find_library("z3"))
def api(name,args,ret):
    f=getattr(z,name); f.argtypes=args; f.restype=ret; return f
ptr=C.c_void_p
config=api("Z3_mk_config",[],ptr)
context=api("Z3_mk_context",[ptr],ptr)
delconfig=api("Z3_del_config",[ptr],None)
delcontext=api("Z3_del_context",[ptr],None)
evaluate=api("Z3_eval_smtlib2_string",[ptr,C.c_char_p],C.c_char_p)
class Solver:
    def __init__(self):
        cfg=config(); self.ctx=context(cfg); delconfig(cfg)
        self.run("(set-option :print-success false)\n(set-option :timeout 16000)")
    def run(self,s):
        ans=evaluate(self.ctx,s.encode()).decode().strip()
        if "(error " in ans: raise RuntimeError(ans[:1000])
        return ans
    def close(self):
        delcontext(self.ctx); self.ctx=None
    def vals(self,variables):
        ans=self.run("(get-value ("+" ".join(variables)+"))")
        pairs=re.findall(r"\((\w+)\s+(-?\d+|\(- \d+\))\)",ans)
        d={k:int(v.replace("(- ","-").replace(")","")) for k,v in pairs}
        assert len(d)==len(variables),(ans,variables)
        return d

def add(xs):
    xs=list(xs)
    return "0" if not xs else xs[0] if len(xs)==1 else "(+ "+" ".join(xs)+")"
def sub(a,b): return "(- "+a+" "+b+")"
def A(i,j): return f"a{i}{j}" if 1<=j<=i<=8 else "0"
def P(k,i): return f"{k}{i}"
def hornexpr(t):
    i,j,k=t
    return sub(add([P("L",s+1) for s in i]+[P("M",s+1) for s in j]),add(P("N",s+1) for s in k))
def slack(t,B):
    i,j,k=t
    return sum(B[0][s] for s in i)+sum(B[1][s] for s in j)-sum(B[2][s] for s in k)

# Name every ordinary LR-array inequality so a displacement can be
# certified by integer lower bounds on these same slacks.
def descriptions():
    d={}
    for i in range(1,9):
        for j in range(1,i+1): d[A(i,j)]=A(i,j)
    for i in range(2,9):
        for j in range(1,i+1):
            d[f"v{i}{j}"]=sub(add([P("L",i-1)]+[A(i-1,t) for t in range(1,j)]),
                                add([P("L",i)]+[A(i,t) for t in range(1,j+1)]))
    for i in range(2,9):
        for j in range(2,i+1):
            d[f"w{i}{j}"]=sub(add(A(t,j-1) for t in range(j-1,i)),
                                add(A(t,j) for t in range(j,i+1)))
    return d
D=descriptions()
def make(p,q,r):
    s=Solver(); code=[]
    def decl(n): code.append(f"(declare-const {n} Int)")
    def define(n,v): code.append(f"(define-fun {n} () Int {v})")
    def ass(v): code.append(f"(assert {v})")
    def eq(n,v): ass(f"(= {n} {v})")
    def ge(n,b): ass(f"(>= {n} {b})")
    for i in range(1,9):
        decl(P("L",i))
        for j in range(1,i+1): decl(A(i,j))
    for i in range(1,9):
        define(P("M",i),add(A(t,i) for t in range(i,9)))
        define(P("N",i),add([P("L",i)]+[A(i,t) for t in range(1,i+1)]))
    for name,e in D.items():
        if e!=name: define(name,e)
        ge(name,0)
    for k in "LMN":
        for i in range(1,8): ge(P(k,i),P(k,i+1))
    eq("L8",0); eq("M8",0)
    ge("L1",5); ge("M1",5)
    for k in "LM":
        eq(P(k,1),P(k,2)); eq(P(k,2),P(k,3))
    eq("N1","N2"); eq("a11","(- M1 1)"); eq("a21",0); eq("a22","a11")
    for i in range(3,9):
        eq(A(i,1),int(i==p)); eq(A(i,2),int(i==q))
        if i>r: eq(A(i,3),0)
    ge(A(r,3),1)
    for k in "LMN":
        define("cost"+k,add(f"(ite (= {P(k,i)} {P(k,j)}) 1 0)" for i,j in combinations(range(1,9),2)))
        ge("9","cost"+k)
    ge("13","(+ costL costM costN)")
    for i in range(1,8):
        define(f"d{i}",sub(add(P(k,t) for k in "LM" for t in range(1,i+1)),
                            add(P("N",t) for t in range(1,i+1))))
        ge(f"d{i}",2 if 2<=i<=6 else 1)
    ass("(or "+" ".join(f"(>= d{i} 4)" for i in range(3,8))+")")
    for t in horn:
        if len(t[0]) in (1,7): ge(hornexpr(t),1)
    s.run("\n".join(code))
    return s
names=[P(k,i) for k in "LMN" for i in range(1,9)]
def exactmodel(s):
    cuts=[]
    while True:
        status=s.run("(check-sat)")
        if status!="sat": return status,None,cuts
        v=s.vals(names)
        B=tuple(tuple(v[P(k,i)] for i in range(1,9)) for k in "LMN")
        bad=[t for t in horn if slack(t,B)<1]
        if not bad: return status,B,cuts
        cuts.extend(bad)
        s.run("\n".join("(assert (>= "+hornexpr(t)+" 1))" for t in bad))
'''
(work/"lift.py").write_text(mod)
from lift import *
from collections import Counter
import json
records=[]
for p,q in [(4,5),(5,6)]:
    for r in range(q+1,9):
        s=make(p,q,r)
        s.run("(assert (<= L1 5))(assert (<= M1 5))")
        status,B,cuts=exactmodel(s)
        print("flag",p,q,r,"width 5",status,"lazy Horn cuts",len(cuts),flush=True)
        if B:
            hist=Counter(flag(T) for T in tableaux(*B))
            assert hist[p,q,r]>0
            records.append(dict(flag=(p,q,r),B=B,hist=list(hist.items()),total=sum(hist.values())))
            print("  boundary",B,"full count",sum(hist.values()),"flagged",hist[p,q,r],flush=True)
        s.close()
(work/"first.json").write_text(json.dumps(records))
```
