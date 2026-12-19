```python
from ctypes import CDLL, c_void_p, c_char_p
from ctypes.util import find_library
from time import monotonic
import re

Z = CDLL(find_library("z3"))
def bind(name, result, *args):
    f = getattr(Z, "Z3_" + name)
    f.argtypes, f.restype = args, result
    return f
mkcfg = bind("mk_config", c_void_p)
delcfg = bind("del_config", None, c_void_p)
mkctx = bind("mk_context", c_void_p, c_void_p)
delctx = bind("del_context", None, c_void_p)
evaluate = bind("eval_smtlib2_string", c_char_p, c_void_p, c_char_p)

pairs = [((1,1,1,1,1), (-2,-1,0,1,1)),
         ((1,1,1,3,3), (1,-1,3,1,-1))]
A = [f"A{i}" for i in range(5)]
B = [f"B{i}" for i in range(5)]
C = ["c", "d"]
names = A+B+C

def scale(k, x):
    if k < 0: return f"(- {scale(-k,x)})"
    return "0" if k == 0 else x if k == 1 else f"(* {k} {x})"

def first(w,i):
    a = abs(w[i])
    cap = (A if w[i]>0 else B)[i]
    return f"(- q {cap})" if a==1 else f"(div (+ (- q {cap}) {a-1}) {a})"

def possible(ws, f, time, H):
    # For differences D_i, the number of positive axis terms lies in
    # [max(0,D_i), min(A_i,B_i+D_i)] on each axis. Its required total
    # is (5q-t+sum D_i)/2, an integer for these carries.
    w = ws[f]
    assert sum(H)%2 == sum(w)%2 == 1
    D = [f"z{i}" for i in range(5)]
    bindings = " ".join(f"({z} (- {scale(h,'q')} {scale(k,'t')}))"
                        for z,h,k in zip(D,H,w))
    low = [f"(ite (> {z} 0) {z} 0)" for z in D]
    high = [f"(ite (< {a} (+ {b} {z})) {a} (+ {b} {z}))" for a,b,z in zip(A,B,D)]
    bounds = [f"(<= (- {b}) {z} {a})" for a,b,z in zip(A,B,D)]
    target = "(+ (- (* 5 q) t) "+" ".join(D)+")"
    bounds += [f"(<= 0 t {C[f]})",
               "(<= (* 2 (+ "+" ".join(low)+")) "+target+" (* 2 (+ "+" ".join(high)+")))"]
    return f"(let ((t {time})) (let ({bindings}) (and {' '.join(bounds)})))"

extra = [(0,"(- q A0)",(1,0,0,2,2)), (1,"(- q A0)",(1,0,2,0,0)),
         (0,"(- q A0)",(1,1,1,2,2)), (1,"(- q A0)",(1,0,2,1,-1)),
         (1,"(- q A0)",(1,-1,2,1,0)), (1,"(- q A0)",(1,-1,2,0,-1)),
         (0,"c",pairs[1][0]), (1,"d",pairs[1][1])]

for num,ws in enumerate(pairs,1):
    g=mkcfg(); z=mkctx(g); delcfg(g)
    def send(s): return evaluate(z,s.encode()).decode().strip()
    try:
        text=["(set-logic QF_LIA)", "(declare-const m Int)", "(assert (>= m 0))",
              "(define-fun q () Int (+ 9 (* 18 m)))"]
        for n in names:
            text += [f"(declare-const {n} Int)", f"(assert (<= 0 {n} (- q 1)))"]
        text += ["(assert (= (+ "+" ".join(names)+") (- (* 10 q) 5)))"]
        for f,w in enumerate(ws):
            for i,k in enumerate(w):
                if k:
                    H=tuple((1 if k>0 else -1) if j==i else 0 for j in range(5))
                    text.append("(assert (not "+possible(ws,f,first(w,i),H)+"))")
        if num==2:
            text += [f"(define-fun W{j} () Bool {possible(ws,*row)})" for j,row in enumerate(extra)]
        assert not send("\n".join(text))
        chosen=[0] if num==2 else []
        end=monotonic()+(190 if num==2 else 55)
        while monotonic()<end-1:
            ms=int(1000*min(48,end-monotonic()))
            forbids="\n".join(f"(assert (not W{j}))" for j in chosen)
            state=send(f"(set-option :timeout {ms})\n(push)\n{forbids}\n(check-sat)")
            print("pair",num,"q=9+18m; extra templates",chosen,"result",state,flush=True)
            if state=="unsat" or num==1: break
            if state=="sat":
                vals=send("(get-value (q "+" ".join(names+[f"W{j}" for j in range(len(extra))])+"))")
                hits=[int(i) for i in re.findall(r"\(W(\d+)\s+true\)",vals)]
                assert hits and not set(hits).intersection(chosen)
                chosen.append(hits[0])
            elif state=="unknown" and len(chosen)<len(extra):
                chosen.append(next(j for j in range(len(extra)) if j not in chosen))
            else: break
            assert not send("(pop)")
        if num==2 and state=="unsat":
            print("Sufficient extras in independent positive-count encoding:",[extra[j] for j in chosen])
    finally:
        delctx(z)
```
