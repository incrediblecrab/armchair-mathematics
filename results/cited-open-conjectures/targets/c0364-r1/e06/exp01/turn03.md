```python
import pathlib, tempfile, sys, time
work = pathlib.Path(tempfile.mkdtemp(prefix="ktt8smt_", dir=".")).resolve()
print("solver audit directory", work, flush=True)
src = r'''
from itertools import combinations, accumulate
from fractions import Fraction
from math import lcm
from functools import lru_cache
import ctypes as C, ctypes.util, re, json
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

V=[(i,j) for j in range(9) for i in range(j+1)]
ix={p:k for k,p in enumerate(V)}
ii=[ix[i,j] for i,j in V if 0<i<j<8]
D=[]
for (a,b),(c,d) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
    for i,j in V:
        P=[(i+a,j+b),(i+c,j+d),(i,j),(i+a+c,j+b+d)]
        if all(p in ix for p in P):
            row=[0]*45
            for p,k in zip(P,(1,1,-1,-1)): row[ix[p]]=k
            D.append(row)
D=np.array(D,dtype=np.int64)
A=D[:,ii].copy()
assert A.shape==(84,21)

@lru_cache(None)
def horns():
    out=[]
    for r in range(1,8):
        subs=list(combinations(range(8),r))
        shapes={tuple(s[i]-i for i in reversed(range(r))):s for s in subs}
        for l,I in shapes.items():
            for n,K in shapes.items():
                if any(a>b for a,b in zip(l,n)): continue
                cells=[(i,j) for i in range(r) for j in range(n[i],l[i],-1)]
                g=[[0]*10 for i in range(r)]
                used=[0]*r
                cnt={}
                def visit(e):
                    if e==len(cells):
                        t=tuple(used)
                        cnt[t]=cnt.get(t,0)+1
                        return
                    i,j=cells[e]
                    for q in range(1+(g[i-1][j] if i else 0),min(i+1,g[i][j+1] or r)+1):
                        if used[q-1]>=8-r or (q>1 and used[q-2]<=used[q-1]): continue
                        g[i][j]=q
                        used[q-1]+=1
                        visit(e+1)
                        used[q-1]-=1
                        g[i][j]=0
                visit(0)
                for m,c in cnt.items():
                    if c==1:
                        J=shapes[m]
                        out.append((I,J,K))
    H=np.zeros((len(out),24),dtype=np.int64)
    for k,(I,J,K) in enumerate(out):
        H[k,list(I)]=1
        H[k,[8+i for i in J]]=1
        H[k,[16+i for i in K]]=-1
    return out,H

lib=C.CDLL(ctypes.util.find_library("z3"))
def fn(name,result,*args):
    f=getattr(lib,"Z3_"+name); f.restype=result; f.argtypes=list(args); return f
ptr=C.c_void_p
mkcfg=fn("mk_config",ptr)
mkctx=fn("mk_context",ptr,ptr)
delcfg=fn("del_config",None,ptr)
delctx=fn("del_context",None,ptr)
ev=fn("eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
seterr=fn("set_error_handler",None,ptr,ptr)
class SMT:
    def __init__(self,ms=6000):
        cfg=mkcfg(); self.ctx=mkctx(cfg); delcfg(cfg); seterr(self.ctx,None)
        self.log=[]
        self.add(f"(set-option :timeout {ms})")
    def run(self,s):
        text=ev(self.ctx,s.encode()).decode().strip()
        if "(error " in text: raise RuntimeError(text[:600])
        return text
    def add(self,s):
        if s:
            ans=self.run(s)
            assert not ans,ans
            self.log.append(s)
    def check(self): return self.run("(check-sat)")
    def vals(self,names):
        text=self.run("(get-value ("+" ".join(names)+"))")
        pairs=re.findall(r"\((\w+)\s+(-?\d+|\(-\s+\d+\))\)",text)
        assert [x for x,y in pairs]==names,text[:400]
        return np.array([int(y if "(" not in y else "-"+y.split()[1][:-1]) for x,y in pairs],dtype=np.int64)
    def close(self):
        if self.ctx: delctx(self.ctx); self.ctx=None

def op(o,terms,empty):
    terms=list(terms)
    if not terms: return empty
    if len(terms)==1: return terms[0]
    return "("+o+" "+" ".join(terms)+")"
def add(xs): return op("+",xs,"0")
def either(xs): return op("or",xs,"false")
def conj(xs): return op("and",xs,"true")
def diff(a,b): return f"(- {a} {b})"
def lin(r,names):
    return diff(add(names[i] for i in np.flatnonzero(r>0)),add(names[i] for i in np.flatnonzero(r<0)))
def dec(n): return f"(declare-const {n} Int)"
def define(n,s): return f"(define-fun {n} () Int {s})"
def ass(s): return f"(assert {s})"
h=[f"h{i}" for i in range(45)]
u=[f"u{i}" for i in range(21)]
v=[f"v{i}" for i in range(21)]
s=[f"s{i}" for i in range(84)]
p=[[f"{c}{i}" for i in range(8)] for c in "lmn"]
def boundary(hh):
    out=[]
    for side in [[ix[0,i] for i in range(9)],[ix[i,8] for i in range(9)],[ix[i,i] for i in range(9)]]:
        out.append(np.diff(hh[side]).tolist())
    return out
def nz(x): return either(f"(distinct {q} 0)" for q in x)
def different(x,y): return either(f"(distinct {a} {b})" for a,b in zip(x,y))
def geodesic(U):
    assert len({tuple(map(int,z)) for z in U})==3 and all(np.any(z) for z in U)
    t=np.maximum(0,-np.min(np.array(U)@A.T,axis=0))
    return [(int(i),int(t[i])) for i in np.flatnonzero(t)]
def block(t): return ass(either(f"(< {s[r]} {j})" for r,j in t))

def common(masks):
    out=[dec(z) for z in h+u+v]+[ass("(= h0 0)")]
    for ns,side in zip(p,[[ix[0,i] for i in range(9)],[ix[i,8] for i in range(9)],[ix[i,i] for i in range(9)]]):
        out.extend(define(ns[i],diff(h[side[i+1]],h[side[i]])) for i in range(8))
    out += [ass("(= l7 0)"),ass("(= m7 0)"),ass("(>= n7 0)")]
    for ns,mask in zip(p,masks):
        for i in range(7):
            rel=">" if mask&(1<<i) else "="
            out.append(ass(f"({rel} {ns[i]} {ns[i+1]})"))
    for j in range(84):
        out.extend([define(s[j],lin(D[j],h)),ass(f"(>= {s[j]} 0)")])
        for z in (u,v): out.append(ass(f"(>= (+ {s[j]} {lin(A[j],z)}) 0)"))
    out.extend(map(ass,[nz(u),nz(v),different(u,v)]))
    return "\n".join(out)

def hornrow(t):
    I,J,K=t
    return ass("(> "+add([p[0][i] for i in I]+[p[1][j] for j in J])+" "+add(p[2][k] for k in K)+")")

def intray(x):
    f=[Fraction(float(z)).limit_denominator(10000) for z in x]
    d=lcm(*(q.denominator for q in f))
    return [int(q*d) for q in f]
def exactrank(g):
    return DomainMatrix.from_list(g.tolist(),ZZ).rank() if len(g) else 0
def cone(hh):
    Z=np.flatnonzero(D@hh==0); G=A[Z]; k=len(Z)
    if not k: return dict(Z=[],span=21,lineality=21,x=[0]*21,y=[])
    lp=linprog(np.r_[np.zeros(21),-np.ones(k)],A_ub=np.c_[-G,np.eye(k)],b_ub=np.zeros(k),
               bounds=[(None,None)]*21+[(0,1)]*k,method="highs")
    assert lp.success,lp.message
    x=intray(lp.x[:21]); y=intray(-lp.ineqlin.marginals)
    P=G.astype(object)@x
    assert min(P)>=0 and min(y)>=0 and not any(np.array(y,dtype=object)@G)
    assert all((a==0)==(b>0) for a,b in zip(P,y))
    return dict(Z=Z.tolist(),span=21-exactrank(G[P==0]),lineality=21-exactrank(G),x=x,y=y)

def fourth(S,U):
    # This is exact fiber enumeration stopped at four. Zero and the two
    # supplied displacements are feasible and distinct; exclude all three.
    q=SMT(8000)
    q.add("\n".join([dec(z) for z in u]+[ass(f"(>= (+ {int(b)} {lin(r,u)}) 0)") for b,r in zip(S,A)]
                    +[ass(nz(u))]+[ass(different(u,[str(int(x)) if x>=0 else f"(- {-int(x)})" for x in z])) for z in U]))
    status=q.check()
    w=q.vals(u) if status=="sat" else None
    if w is not None: assert min(S+A@w)>=0 and np.any(w) and all(np.any(w!=z) for z in U)
    replay="\n".join(q.log)+"\n(check-sat)\n" if status=="unsat" else None
    q.close()
    return status,w,replay
'''
(work/"engine.py").write_text(src)
sys.path.insert(0,str(work))
from engine import *
from collections import Counter
ts=time.monotonic()
rows,H=horns()
print("proper Horn rows",sorted(Counter(map(lambda t:len(t[0]),rows)).items()),
      "generation seconds",round(time.monotonic()-ts,2),flush=True)
B0=[[3,2,2,1,1,1,1,0],[4,3,3,2,2,1,1,0],[6,5,5,3,3,2,2,1]]
print("previous six-hive boundary: minimum proper Horn slack",min(H@np.array(sum(B0,[]))),flush=True)

masks=(69,85,85)
q=SMT(6500)
q.add(common(masks))
used={k for k,(I,J,K) in enumerate(rows) if len(I) in (1,7) or I==J==K==tuple(range(len(I)))}
q.add("\n".join(hornrow(rows[k]) for k in sorted(used)))
prev=pathlib.Path("/home/runner/work/_temp/w/hive8audit_7f557yod/shell13.json")
prior=json.loads(prev.read_text())["clauses"] if prev.is_file() else []
for z in prior: assert geodesic(z["u"])==[tuple(x) for x in z["t"]]
q.add("\n".join(block(z["t"]) for z in prior))
print("unbounded masks",masks,"initial Horn rows",len(used),"prior displacement clauses",len(prior),flush=True)
result=Counter()
records=[]
end=time.monotonic()+80
for it in range(100):
    if time.monotonic()>end: break
    st=q.check()
    if st!="sat":
        result[st]+=1
        print("anchor solver",st,"at iteration",it,flush=True)
        break
    val=q.vals(h+u+v); hh=val[:45]; U=[val[45:66],val[66:]]
    S=D@hh
    assert min(S)>=0 and all(min(S+A@z)>=0 for z in U)
    assert all(np.any(z) for z in U) and np.any(U[0]!=U[1])
    B=boundary(hh)
    hv=H@np.array(sum(B,[]))
    assert min(hv)>=0
    tight=list(map(int,np.flatnonzero(hv==0)))
    if tight:
        assert not used.intersection(tight)
        q.add("\n".join(hornrow(rows[k]) for k in tight)); used.update(tight)
        result["Horn-tight models"]+=1
        continue
    rec=dict(B=B,h=hh.tolist(),others=[z.tolist() for z in U],**cone(hh))
    if rec["span"]<=2 and rec["lineality"]<=1:
        rec["type"]="zero"
        q.add(ass(either(f"(> {s[k]} 0)" for k in rec["Z"])))
    else:
        status,w,replay=fourth(S,U)
        if status=="sat":
            U.append(w)
            rec.update(type="threshold",u=[z.tolist() for z in U],t=geodesic(U))
            assert all(S[k]>=j for k,j in rec["t"])
            q.add(block(rec["t"]))
        elif status=="unsat":
            rec.update(type="candidate",fixed_fiber_unsat=replay)
        else:
            rec.update(type="fixed fiber unknown")
    records.append(rec); result[rec["type"]]+=1
    if len(records)==1 or rec["type"] in ("candidate","fixed fiber unknown"):
        print("strict model",B,"min Horn",int(min(hv)),"span",rec["span"],
              "lineality",rec["lineality"],"outcome",rec["type"],flush=True)
    if rec["type"] in ("candidate","fixed fiber unknown"): break
(work/"round3.json").write_text(json.dumps(dict(masks=masks,prior_directory=str(prev),records=records,
                                               active_horns=sorted(used),status=dict(result))))
(work/"round3.smt2").write_text("\n".join(q.log)+"\n(check-sat)\n")
q.close()
print("round outcomes",dict(result),"active Horn inequalities",len(used),"audit",str(work),flush=True)
```
