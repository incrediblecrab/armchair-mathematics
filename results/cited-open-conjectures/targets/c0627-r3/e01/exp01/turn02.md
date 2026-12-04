```python
from ctypes import CDLL, c_void_p, c_char_p, c_uint
from ctypes.util import find_library
from itertools import product
import re, shutil

pairs = [
    ((1,1,1,1,1), (-2,-1,0,1,1)),
    ((1,1,1,3,3), (1,-1,3,1,-1)),
]
names = [f"a{i}" for i in range(5)] + [f"b{i}" for i in range(5)] + ["c","d"]
lib = find_library("z3")
print("available:", {k:find_library(k) for k in ("z3","isl")}, "c++:",shutil.which("c++"), flush=True)

def oracle(q, u, v, caps):
    A,B,c,d = caps[:5],caps[5:10],*caps[10:]
    for s in range(c+d+1):
        for x in range(max(0,s-d),min(s,c)+1):
            y = s-x
            L = 5*q-s
            choices = []
            for a,b,w,z in zip(A,B,u,v):
                r = (-w*x-z*y) % q
                choices.append([t for t in (r,r-q) if -b <= t <= a])
            for D in product(*choices):
                if (L-sum(D))%2 == 0 and sum(map(abs,D)) <= L <= sum(
                    a+b-abs(a-b-t) for a,b,t in zip(A,B,D)
                ):
                    return x,y,D
    return None

def script(u,v,fixed,timeout):
    s = [f"(set-option :timeout {timeout})","(set-logic QF_LIA)",
         "(define-fun ab ((z Int)) Int (ite (>= z 0) z (- z)))"]
    def decl(n):
        s.append(f"(declare-const {n} Int)")
    def add(expr):
        s.append(f"(assert {expr})")
    def define(n,expr):
        s.append(f"(define-fun {n} () Int {expr})")
    decl("q")
    if fixed:
        add(f"(= q {fixed})")
    else:
        decl("h")
        add("(>= h 0)")
        add("(= q (+ 9 (* 18 h)))")
    for n in names:
        decl(n)
        add(f"(and (>= {n} 0) (< {n} q))")
    add(f"(= (+ {' '.join(names)}) (- (* 10 q) 5))")
    for f,(w,cap) in enumerate(zip((u,v),("c","d"))):
        for i,k in enumerate(w):
            if k == 0:
                continue
            # One wrapped axis; take the first t where its oriented cap
            # can accommodate the difference. For odd q this has odd carry.
            t = f"t{f}_{i}"
            oriented = names[i if k>0 else 5+i]
            define(t,f"(div (+ (- q {oriented}) {abs(k)-1}) {abs(k)})")
            valid = [f"(<= {t} {cap})"]
            ds = []
            for j,kj in enumerate(w):
                z = f"z{f}_{i}_{j}"
                wrap = "0" if j != i else ("q" if k>0 else "(- q)")
                mult = str(kj) if kj>=0 else f"(- {-kj})"
                define(z,f"(- {wrap} (* {mult} {t}))")
                valid += [f"(<= (- b{j}) {z})",f"(<= {z} a{j})"]
                ds.append(z)
            L = f"(- (* 5 q) {t})"
            lo = "(+ "+" ".join(f"(ab {z})" for z in ds)+")"
            loss = "(+ "+" ".join(f"(ab (- a{j} b{j} {z}))" for j,z in enumerate(ds))+")"
            hi = f"(- (* 10 q) 5 c d {loss})"
            valid += [f"(<= {lo} {L})",f"(<= {L} {hi})"]
            assert sum(w)%2 == 1
            add("(not (and "+" ".join(valid)+"))")
    return "\n".join(s)

if lib:
    Z = CDLL(lib)
    def sig(n,ret,*args):
        f = getattr(Z,"Z3_"+n)
        f.argtypes,f.restype = args,ret
        return f
    cfg = sig("mk_config",c_void_p)
    delcfg = sig("del_config",None,c_void_p)
    ctx = sig("mk_context",c_void_p,c_void_p)
    delctx = sig("del_context",None,c_void_p)
    ev = sig("eval_smtlib2_string",c_char_p,c_void_p,c_char_p)
    for fixed,ms in [(9,10000),(27,15000),(81,18000),(None,32000)]:
        for idx,(u,v) in enumerate(pairs,1):
            a = cfg()
            z = ctx(a)
            delcfg(a)
            out = ev(z,(script(u,v,fixed,ms)+"\n(check-sat)").encode()).decode().strip()
            print("pair",idx,"q",fixed or "9 mod 18","caps evading earliest single wraps:",out,flush=True)
            if out == "sat":
                vals = ev(z,("(get-value (q "+" ".join(names)+"))").encode()).decode()
                m = dict((k,int(vv)) for k,vv in re.findall(r"\((\w+)\s+(\d+)\)",vals))
                q = m["q"]
                caps = tuple(m[n] for n in names)
                assert all(0<=c<q for c in caps) and sum(caps)==10*q-5
                print("model:",q,caps,"full oracle:",oracle(q,u,v,caps) if q <= 243 else "not run",flush=True)
            delctx(z)
else:
    # Deterministic stress test: concentrate all deficits on at most
    # three of the twelve types, with one cap zero and one cap <= 6.
    for q in (27,81):
        M = 2*q-7
        ts = set()
        for i,j,k in product(range(12),repeat=3):
            if len({i,j,k})<3:
                continue
            for b in range(7):
                E = [0]*12
                E[i],E[j] = q-1,q-1-b
                E[k] = M-E[i]-E[j]
                if 0<=E[k]<q:
                    ts.add(tuple(q-1-e for e in E))
        for idx,(u,v) in enumerate(pairs,1):
            miss = [t for t in sorted(ts) if oracle(q,u,v,t) is None]
            print("pair",idx,"q",q,"concentrated tuples",len(ts),"absent",len(miss),"example",miss[:1],flush=True)
```
