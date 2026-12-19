```python
from pathlib import Path
w=Path("/tmp/vamos12-tkwncesc")
(w/"model.py").write_text(r'''
from base import *
from itertools import chain
import ctypes as ct, ctypes.util, time

def sm_sum(xs):
    xs=list(map(str,xs))
    return "0" if not xs else xs[0] if len(xs)==1 else "(+ "+" ".join(xs)+")"
def mul(n,x):
    return "0" if not n else str(x) if n==1 else f"(* {n} {x})"
def lin(xs):
    return sm_sum(mul(n,x) for n,x in xs if n)
def model(T,t):
    f=[]; add=f.append
    def var(x,sort):
        add(f"(declare-const {x} {sort})")
        return x
    def ass(x): add(f"(assert {x})")
    def eq(x,y): ass(f"(= {x} {y})")
    def ge(x,y): ass(f"(>= {x} {y})")
    def define(x,sort,y):
        add(f"(define-fun {x} () {sort} {y})")
        return x
    ht={0:"0",E:"12",**{p:"0" for p in pts(E)}}
    lo={g:(t if g==T else 0) for g in L+H}
    hi={g:t if sub(g,T) or (g in H and (g&T).bit_count()==2)
        else min(t,12-t) for g in L+H}
    sel={}
    for g in L+H:
        if lo[g]==hi[g]:
            ht[g]=str(lo[g]);sel[g]={lo[g]:"true"};continue
        # The threshold variables encode a unique integer height without
        # branching on integer equalities in the arithmetic solver.
        y={0:"true",hi[g]+1:"false"}
        for i in range(1,hi[g]+1):
            y[i]=var(f"y{g}_{i}","Bool")
            if i>=2: ass(f"(=> {y[i]} {y[i-1]})")
        ht[g]=define(f"h{g}","Real",sm_sum(f"(ite {y[i]} 1.0 0.0)" for i in range(1,hi[g]+1)))
        sel[g]={i:f"(and {y[i]} (not {y[i+1]}))" for i in range(hi[g]+1)}
    ass("(or "+" ".join(f"(>= {ht[l]} 2)" for l in L)+")")
    ass("(or "+" ".join(f"(>= {ht[g]} 1)" for g in L+H if sub(g,X))+")")
    # Local rank-two restrictions: star sums and disjoint edge pairs.
    # These imply [empty,H] by fractional matching duality on <=4
    # vertices (extreme fractional matchings are edges and odd cycles).
    for h in H:
        edges=[l for l in L if sub(l,h)]
        for p in pts(h):ge(ht[h],sm_sum(ht[l] for l in edges if sub(p,l)))
        for l,j in combinations(edges,2):
            if not l&j: ge(ht[h],sm_sum((ht[l],ht[j])))
    # Rational weights for [empty,E] and each [p,E], with the
    # mandatory singleton lower bounds subtracted on the latter.
    for u in (0,)+pts(E):
        qs=pts(E^u); weights={}
        for q in qs:
            z=var(f"z{u}_{q}","Real"); ge(z,0)
            weights[q]=sm_sum([z,ht[u|q]]) if u else z
        eq(sm_sum(weights.values()),12)
        for g in (H if u else L+H):
            if sub(u,g):ge(sm_sum(weights[q] for q in qs if q&g),ht[g])
    V=["1728"]; P=["165"]
    for h in H:
        for i,yes in sel[h].items():
            if i: V.append(f"(ite {yes} {-i**3} 0)")
            if i>=3: P.append(f"(ite {yes} {-C(i,3)} 0)")
    for l in L:
        m=len(inc[l])-1
        d=var(f"d{l}","Real")
        eq(sm_sum([d]+[ht[h] for h in inc[l]]),sm_sum([12,mul(m,ht[l])]))
        # Disaggregated delta; sum selects the single active copy.
        pieces=[]
        for i,yes in sel[l].items():
            z=var(f"d{l}_{i}","Real")
            ge(z,0); ge(f"(ite {yes} {12-i}.0 0.0)",z);pieces.append(z)
            if i:
                V.extend((f"(ite {yes} {m*i**3} 0)",mul(-3*i*i,z)))
            if i>=2:
                P.extend((f"(ite {yes} {C(i,2)+m*C(i,3)} 0)",mul(-C(i,2),z)))
        eq(d,sm_sum(pieces))
    ge(sm_sum(V),1);ge(-1,sm_sum(P))
    return "\n".join(f),ht

zlib=ct.CDLL(ctypes.util.find_library("z3"))
def sig(n,rest,*args):
    f=getattr(zlib,n); f.restype=rest;f.argtypes=args;return f
ptr=ct.c_void_p
mkcfg=sig("Z3_mk_config",ptr)
mkctx=sig("Z3_mk_context",ptr,ptr)
delctx=sig("Z3_del_context",None,ptr)
delcfg=sig("Z3_del_config",None,ptr)
ev=sig("Z3_eval_smtlib2_string",ct.c_char_p,ptr,ct.c_char_p)
def solve(T,t,ms=8000):
    s,ht=model(T,t)
    cfg=mkcfg();ctx=mkctx(cfg);delcfg(cfg)
    try:
        # Keep the SMT parser in incremental mode to export any model.
        script=f"(set-option :timeout {ms})\n"+s+"\n(check-sat)"
        start=time.monotonic()
        out=ev(ctx,script.encode()).decode().strip()
        print(name(T),t,"SMT",out[:200],round(time.monotonic()-start,2),flush=True)
        if out=='sat':
            keys=[ht[g] for g in L+H if not ht[g].isdigit()]
            keys +=[f"z{u}_{q}" for u in (0,)+pts(E) for q in pts(E^u)]
            print(ev(ctx,("(get-value ("+" ".join(keys)+"))").encode()).decode(),flush=True)
        return out
    finally:delctx(ctx)
''')
import sys
sys.path.insert(0,str(w))
from model import *
for t in (4,10):
    for T in reps: solve(T,t,3500)
```
