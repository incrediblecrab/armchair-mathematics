```python
from pathlib import Path
from itertools import combinations as ch, permutations, product
from collections import Counter
import ctypes as ct
from ctypes.util import find_library
from time import monotonic
print("prior files available:", {f:Path(f).is_file() for f in ("vamos_exp.py","vamos_closure.py")},flush=True)

src=r'''
from itertools import combinations as ch, permutations, product
from collections import Counter
import ctypes as ct
from ctypes.util import find_library
E=255
pts=[1<<i for i in range(8)]
def sub(s,n): return [sum(t) for t in ch([p for p in pts if p&s],n)]
pairs=[17,34,68,136]; X=85
Q=[p|q for p,q in ch(pairs,2) if p|q!=X]
H=Q+[h for h in sub(E,3) if all(h&k!=h for k in Q)]
L=sub(E,2)
I={l:[h for h in H if h&l==l] for l in L}
J={h:sub(h,2) for h in H}
gp=[]
for perm in permutations(range(4)):
    if {perm[0],perm[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        im=[1<<(perm[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        gp.append({s:sum(im[i] for i in range(8) if s&(1<<i)) for s in L+H})
def canon(S,g=gp):
    v=tuple(sorted(S))
    return not any(tuple(sorted(f[s] for s in S))<v for f in g)
z=ct.CDLL(find_library("z3"))
def sig(n,rest,*args):
    f=getattr(z,n);f.argtypes=list(args);f.restype=rest;return f
ptr=ct.c_void_p
mkcfg=sig("Z3_mk_config",ptr)
mkctx=sig("Z3_mk_context",ptr,ptr)
delctx=sig("Z3_del_context",None,ptr)
delcfg=sig("Z3_del_config",None,ptr)
ev=sig("Z3_eval_smtlib2_string",ct.c_char_p,ptr,ct.c_char_p)
def smt(cmd):
    cfg=mkcfg();ctx=mkctx(cfg);delcfg(cfg)
    try:return ev(ctx,cmd.encode()).decode().strip()
    finally:delctx(ctx)
def plus(xs):
    xs=list(map(str,xs))
    return "(+ "+" ".join(xs)+")" if len(xs)>1 else xs[0] if xs else "0"
def ds(x,t):return f"(declare-const {x} {t})"
def ass(s):return f"(assert {s})"
def ge(x,y):return ass(f"(>= {x} {y})")
def eq(x,y):return ass(f"(= {x} {y})")
def le(x,y):return ge(y,x)
def table6(S,timeout=4000):
    # m=2,max c<=3. Threshold indicators encode the full finite
    # tables, including all light heights. Rational witnesses for
    # [empty,E], [point,E]. Local stars and disjoint matchings cover
    # [point,H] and [empty,H], respectively, together. [l,E] is a
    # partition and its constraint is exactly the defining slack.
    cs=[f"(set-option :timeout {timeout})","(set-logic QF_LRA)"]
    b={};c={}
    for l in L:
        if l in S:b[l]="2";continue
        x=f"e{l}";cs.append(ds(x,"Bool"));b[l]=f"(ite {x} 1 0)"
    for h in H:
        t=f"t{h}";cs.append(ds(t,"Bool"))
        if any(l in S for l in J[h]):c[h]=f"(ite {t} 3 2)"
        else:
            x=f"u{h}";y=f"v{h}"
            cs.extend([ds(x,"Bool"),ds(y,"Bool"),ass(f"(=> {t} {y})"),ass(f"(=> {y} {x})")])
            c[h]=f"(ite {t} 3 (ite {y} 2 (ite {x} 1 0)))"
        for p in sub(h,1):
            cs.append(le(plus(b[p|q] for q in sub(h^p,1)),c[h]))
        for l,j in ch(J[h],2):
            if not l&j:cs.append(le(plus([b[l],b[j]]),c[h]))
    for l in L:
        cs.append(le(plus(c[h] for h in I[l]),f"(+ 6 (* {len(I[l])-1} {b[l]}))"))
    for u in [0]+pts:
        w={p:f"w{u}_{p}" for p in pts if not p&u}
        cs+= [ds(x,"Real") for x in w.values()]
        cs+= [ge(x,b[u|p] if u else "0") for p,x in w.items()]
        cs.append(eq(plus(w.values()),6))
        for s in (H if u else L+H):
            if s&u!=u:continue
            cs.append(ge(plus(x for p,x in w.items() if p&s),c[s] if s in c else b[s]))
    # No plane contains two heavy lines in this slice. An incident
    # height-three plane has Euler marginal 0; a nonincident one -1.
    free=[f"t{h}" for h in H if not set(S)&set(J[h])]
    cs.append(ass(f"((_ at-least {11-3*len(S)}) {' '.join(free)})"))
    cs.append("(check-sat)")
    return "\n".join(cs)
def heavy6(n):
    for S in ch(L,n):
        if any(i&j or any(h in I[i] for h in I[j]) for i,j in ch(S,2)):continue
        if canon(S):yield S
'''
Path("vamos_table6.py").write_text(src)
exec(src)
assert smt("(set-logic QF_LRA)(declare-const x Bool)(assert ((_ at-least 1) x))(check-sat)")=="sat"
print("a=6, max c<=3: heavy support orbits",{n:len(list(heavy6(n))) for n in (1,2,3)},flush=True)
start=monotonic()
stats=Counter()
pending=[]
for n in (3,2,1):
    for S in heavy6(n):
        if monotonic()-start>248:
            stats[n,"not run"]+=1;pending.append(S);continue
        r=smt(table6(S,2500))
        assert r in ("unsat","sat","unknown"),r
        stats[n,r]+=1
        if r!="unsat":pending.append(S)
    print("completed n=",n,"status",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
print("pending",pending,flush=True)
```


