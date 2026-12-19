```python
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from itertools import product
from time import monotonic
import re

u, v = (1,1,1,3,3), (1,-1,3,1,-1)
ws = (u,v)
names = [f"a{i}" for i in range(5)] + [f"b{i}" for i in range(5)] + ["c","d"]
Z = CDLL(find_library("z3"))
def sig(n,ret,*args):
    f = getattr(Z,"Z3_"+n)
    f.argtypes,f.restype = args,ret
    return f
cfg = sig("mk_config",c_void_p)
delcfg = sig("del_config",None,c_void_p)
ctx = sig("mk_context",c_void_p,c_void_p)
delctx = sig("del_context",None,c_void_p)
ev = sig("eval_smtlib2_string",c_char_p,c_void_p,c_char_p)
def send(z,s):
    return ev(z,s.encode()).decode().strip()
def mul(k,e):
    if k < 0: return f"(- {mul(-k,e)})"
    return "0" if not k else e if k == 1 else f"(* {k} {e})"

# A time template is (coefficient of q, cap index or -1, coefficient
# of that cap, constant, divisor); evaluate using floor division.
def val(T,q,C):
    m,j,k,b,p = T
    return (m*q+(k*C[j] if j>=0 else 0)+b)//p
def smt(T):
    m,j,k,b,p = T
    bits = ([mul(m,"q")] if m else []) + ([mul(k,names[j])] if k else [])
    if b: bits += [str(b) if b>0 else f"(- {-b})"]
    e = bits[0] if len(bits)==1 else "(+ "+" ".join(bits)+")" if bits else "0"
    return e if p==1 else f"(div {e} {p})"
def earliest(w,i):
    a=abs(w[i])
    return (1, i if w[i]>0 else 5+i, -1, a-1, a)

templates = [[],[]]
for f,w in enumerate(ws):
    T = [earliest(w,i) for i in range(5)]
    T += [(0,-1,0,1,1),(1,-1,0,0,3),(1,-1,0,0,2),
          (2,-1,0,0,3),(0,10+f,1,0,1)]
    for i,k in enumerate(w):
        a=abs(k)
        pos,neg=(i,5+i) if k>0 else (5+i,i)
        for h in range(a+1):
            T += [(h,pos,-1,a-1,a),(h,neg,1,0,a)]
    templates[f]=list(dict.fromkeys(T))

known={}
def make_cut(f,T,H):
    assert sum(H)%2 and sum(ws[f])%2
    checks = ["(>= t 0)",f"(<= t {names[10+f]})"]
    ds = []
    for i,(h,w) in enumerate(zip(H,ws[f])):
        d = f"z{i}"
        ds.append(f"({d} (- {mul(h,'q')} {mul(w,'t')}))")
        checks.extend([f"(<= (- b{i}) {d})",f"(<= {d} a{i})"])
    lo = "(+ "+" ".join(f"(ab z{i})" for i in range(5))+")"
    loss = "(+ "+" ".join(f"(ab (- a{i} b{i} z{i}))" for i in range(5))+")"
    checks.extend([f"(<= {lo} (- (* 5 q) t))",
                   f"(<= (- (* 5 q) t) (- (* 10 q) 5 c d {loss}))"])
    return "(assert (not (let ((t "+smt(T)+")) (let ("+" ".join(ds)+") (and "+" ".join(checks)+")))))"
for f,w in enumerate(ws):
    for i,k in enumerate(w):
        H=tuple((1 if k>0 else -1) if j==i else 0 for j in range(5))
        key=(f,earliest(w,i),H)
        known[key]=make_cut(*key)

def hits(f,t,q,C):
    if not 0 <= t <= C[10+f]: return []
    opts=[]
    for i,w in enumerate(ws[f]):
        r=(-w*t)%q
        opts.append([d for d in (r,r-q) if -C[5+i]<=d<=C[i]])
    out=[]
    for D in product(*opts):
        H=tuple((d+w*t)//q for d,w in zip(D,ws[f]))
        if sum(H)%2==0: continue
        lo=sum(map(abs,D))
        hi=sum(C[i]+C[5+i]-abs(C[i]-C[5+i]-D[i]) for i in range(5))
        if lo<=5*q-t<=hi:
            out.append(H)
    return out

deadline=monotonic()+272
def solve(fixed,budget):
    a=cfg(); z=ctx(a); delcfg(a)
    try:
        expiry=min(deadline,monotonic()+budget)
        text=["(set-logic QF_LIA)","(define-fun ab ((z Int)) Int (ite (>= z 0) z (- z)))",
              "(declare-const q Int)"]
        if fixed:
            text.append(f"(assert (= q {fixed}))")
        else:
            text += ["(declare-const m Int)","(assert (>= m 0))","(assert (= q (+ 9 (* 18 m))))"]
        for n in names:
            text += [f"(declare-const {n} Int)",f"(assert (and (>= {n} 0) (< {n} q)))"]
        text += ["(assert (= (+ "+" ".join(names)+") (- (* 10 q) 5)))"]+list(known.values())
        assert not send(z,"\n".join(text))
        for iteration in range(80):
            ms=int(min(35,expiry-monotonic())*1000)
            if ms<1000: return "budget"
            status=send(z,f"(set-option :timeout {ms})\n(check-sat)")
            if status!="sat":
                print("q",fixed or "9+18m","status",status,"cuts",len(known),"iteration",iteration,flush=True)
                return status
            vals=send(z,"(get-value (q "+" ".join(names)+"))")
            M={n:int(s) for n,s in re.findall(r"\((\w+)\s+(\d+)\)",vals)}
            q=M["q"]; C=tuple(M[n] for n in names)
            assert all(0<=a<q for a in C) and sum(C)==10*q-5
            new={}
            for f in range(2):
                count=0
                for T in templates[f]:
                    keys=[(f,T,H) for H in hits(f,val(T,q,C),q,C)]
                    if not keys: continue
                    assert not any(key in known for key in keys)
                    for key in keys: new[key]=make_cut(*key)
                    count+=1
                    if count==2: break
            print("model",q,C,"additional cuts",len(new),flush=True)
            if not new:
                print("No single-diagonal template hit; not a counterexample certificate.",flush=True)
                return "uncovered"
            assert not send(z,"\n".join(new.values()))
            known.update(new)
    finally:
        delctx(z)

status=solve(None,150)
if status!="unsat":
    for q in (27,81,243):
        if monotonic()+4<deadline: solve(q,38)
if status=="unsat":
    print("Supplemental (diagonal index, time template, carry vector) certificates:",
          list(known)[10:],flush=True)
```
