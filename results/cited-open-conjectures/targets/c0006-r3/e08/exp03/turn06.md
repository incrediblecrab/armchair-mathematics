```python
from itertools import permutations, product
from collections import Counter
import ctypes as C
from ctypes.util import find_library
from time import monotonic
import re

lib = C.CDLL(find_library("z3"))
def bind(name, res, *args):
    f = getattr(lib, name)
    f.restype, f.argtypes = res, list(args)
    return f
p, s = C.c_void_p, C.c_char_p
cfg = bind("Z3_mk_config", p)()
mk = bind("Z3_mk_context", p, p)
ev = bind("Z3_eval_smtlib2_string", s, p, s)
dc = bind("Z3_del_context", None, p)
def solve(script, names):
    ctx = mk(cfg)
    try:
        ans = ev(ctx, (script+"\n(check-sat)").encode()).decode().strip()
        assert ans in ("sat","unsat"), ans
        if ans == "unsat":
            return None
        raw = ev(ctx, ("(get-value ("+" ".join(names)+"))").encode()).decode()
        model = {k:int(v) for k,v in re.findall(r"\((\w+)\s+(\d+)\)",raw)}
        assert set(model)==set(names), raw
        return model
    finally:
        dc(ctx)

def blue(a,b):
    return (a-b)%5 in (0,1,4)
perms = list(permutations(range(5)))
def canon(P):
    return min(tuple(s*(x-P[0])%5 for x in P) for s in (-1,1))
first = sorted(set(map(canon,perms)))

# Known layers on either side of an optional, arbitrary unknown middle.
# Test all outsiders in the known runs. An unknown middle is allowed to
# supply an incompatible neighbour at ANY index in its clique projection:
# this is an overapproximation, so UNSAT still excludes every actual middle.
def instance(left,right,middle):
    W = sum(left+right,())
    cut = 5*len(left)
    H = ["h"+str(r) for r in range(len(W))]
    names = ["t"]+H
    lines = ["(set-logic QF_LIA)"]+[f"(declare-const {n} Int)" for n in names]
    def require(f):
        lines.append(f"(assert {f})")
    def define(n,f):
        lines.append(f"(define-fun {n} () Int {f})")
        return n
    for h in H:
        require(f"(>= {h} 1)")
    for x in range(5):
        tot = "(+ "+" ".join(h for h,y in zip(H,W) if x==y)+")"
        require(f"({'<' if middle else '='} {tot} t)")
    for i in range(5):
        e = (i,(i+1)%5)
        front = [r for r in range(cut) if W[r] in e]
        back = [r for r in range(cut,len(W)) if W[r] in e]
        # All clique indices are zero-based, increasing from the left.
        D = ["0"]
        for j,r in enumerate(front):
            D.append(define(f"f{i}_{j}",f"(+ {D[-1]} {H[r]})"))
        E = ["(+ t t)"]
        for j,r in enumerate(reversed(back)):
            E.append(define(f"b{i}_{j}",f"(- {E[-1]} {H[r]})"))
        E.reverse()
        intervals = [(D[j],D[j+1],W[r]) for j,r in enumerate(front)]
        if middle:
            intervals.append((D[-1],E[0],None))
        intervals.extend((E[j],E[j+1],W[r]) for j,r in enumerate(back))
        seen = set()
        for r,x in enumerate(W):
            if x in e or not any(blue(x,y) for y in e):
                continue
            rank = (D[sum(j<r for j in front)] if r<cut
                    else E[sum(j<r for j in back)])
            if (rank,x) in seen:
                continue
            seen.add((rank,x))
            if rank=="0":
                if blue(x,W[back[-1]]):
                    return None,None
                continue
            q = define(f"q{i}_{r}",f"(- (+ t t) {rank})")
            low = define(f"l{i}_{r}",f"(- {q} (ite (< {rank} t) 1 0))")
            high = define(f"u{i}_{r}",f"(+ {q} (ite (> {rank} t) 1 0))")
            bad = [f"(and (<= {lo} {high}) (< {low} {hi}))"
                   for lo,hi,y in intervals if y is None or not blue(x,y)]
            require("(or "+" ".join(bad)+")")
    return "\n".join(lines),names

def score(W):
    L = [1]*len(W)
    R = L.copy()
    best = 1
    for d in range(1,len(W)):
        left,right = L[:-1],R[1:]
        ok = [blue(a,b) for a,b in zip(W,W[d:])]
        L = [max(l,r+1 if o else 0) for l,r,o in zip(left,right,ok)]
        R = [max(r,l+1 if o else 0) for l,r,o in zip(left,right,ok)]
        best = max(best,L[-1])
    return best

def check(left,right,middle):
    script,names = instance(left,right,middle)
    return None if script is None else solve(script,names)

start = monotonic()
outer = []
hist = Counter()
for A,B in product(first,perms):
    script,names = instance((A,),(B,),True)
    if script is None:
        hist["immediate"] += 1
        continue
    ans = solve(script,names)
    if ans is None:
        hist["other UNSAT"] += 1
    else:
        hist["unresolved"] += 1
        outer.append((A,B))
print("arbitrary positive outer widths, any nonempty balanced-completion middle:",
      dict(hist),"surviving outer pairs:",outer,flush=True)

# For each surviving pair insert a whole third permutation with arbitrary
# positive widths. Unlike the middle relaxation, this test is exact.
winners = []
three = Counter()
for A,B in outer:
    for M in perms:
        ans = check((A,M),(B,),False)
        if ans is None:
            three["UNSAT"] += 1
        else:
            t = ans["t"]
            caps = tuple(ans["h"+str(r)] for r in range(15))
            W = [x for x,h in zip(A+M+B,caps) for _ in range(h)]
            P = score(W)
            three["SAT without a clique insertion"] += 1
            if len(winners)<3 or P==2*t:
                winners.append((A,M,B,t,caps,P))
            if P==2*t:
                print("CANDIDATE",winners[-1],flush=True)
                break
    if winners and winners[-1][-1]==2*winners[-1][3]:
        break
print("three-layer remaining cases:",dict(three),"examples:",winners[:5],
      "seconds",round(monotonic()-start,2),flush=True)
bind("Z3_del_config",None,p)(cfg)
```
