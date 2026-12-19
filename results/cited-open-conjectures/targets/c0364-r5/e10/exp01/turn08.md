```python
import ctypes as C
from ctypes.util import find_library
from itertools import product, combinations
from functools import cache
from collections import Counter
import re, time
import numpy as np

# Reduce the ALL-SIZES rank-five seed search to possible shapes of a
# three-point hive fiber. A complete decreasing move set connects each
# fiber to its lexicographic minimum, irrespective of the boundary.
start=time.monotonic()
K=[(r,j) for r in range(2,5) for j in range(1,r)]
idx={p:i for i,p in enumerate(K)}
rh=[]
for r in range(1,6):
    for j in range(1,r+1):
        if j<r:
            rh.extend([((r,j),(r-1,j-1),(r,j-1),(r-1,j)),
                       ((r-1,j-1),(r-1,j),(r-2,j-1),(r,j))])
        if j>=2:
            rh.append(((r-1,j-1),(r,j-1),(r-1,j-2),(r,j)))
M=np.array([[sum(z for p,z in zip(t,(1,1,-1,-1)) if p==q)
             for q in K] for t in rh],dtype=np.int64)
assert M.shape==(30,6)
zero=(0,)*6

P,I,S=C.c_void_p,C.c_int,C.c_char_p
lib=C.CDLL(find_library("z3"))
def bind(name,ret,*args):
    f=getattr(lib,"Z3_"+name); f.restype=ret; f.argtypes=list(args); return f
mkcfg=bind("mk_config",P); setparam=bind("set_param_value",None,P,S,S)
mkctx=bind("mk_context",P,P); delcfg=bind("del_config",None,P)
delctx=bind("del_context",None,P); mksol=bind("mk_solver",P,P)
ref=bind("solver_inc_ref",None,P,P); load=bind("solver_from_string",None,P,P,S)
check=bind("solver_check",I,P,P); model=bind("solver_get_model",P,P,P)
mref=bind("model_inc_ref",None,P,P); sort=bind("mk_int_sort",P,P)
sym=bind("mk_string_symbol",P,P,S); var=bind("mk_const",P,P,P,P)
ev=bind("model_eval",C.c_bool,P,P,P,C.c_bool,C.POINTER(P))
show=bind("ast_to_string",S,P,P); unknown=bind("solver_get_reason_unknown",S,P,P)
def solve(names,assertions):
    cfg=mkcfg(); setparam(cfg,b"timeout",b"40000")
    c=mkctx(cfg); delcfg(cfg)
    try:
        sol=mksol(c); ref(c,sol)
        txt="\n".join(["(declare-const "+n+" Int)" for n in names]+
                      ["(assert "+q+")" for q in assertions])
        load(c,sol,txt.encode()); z=check(c,sol)
        if z==-1: return None
        if z!=1: raise RuntimeError(unknown(c,sol))
        md=model(c,sol); mref(c,md); k=sort(c); out=[]
        for n in names:
            a=var(c,sym(c,n.encode()),k); v=P()
            assert ev(c,md,a,True,C.byref(v))
            t=show(c,v).decode()
            out.append(-int(t[3:-1]) if t.startswith("(- ") else int(t))
        return tuple(out)
    finally: delctx(c)

def join(op,ts):
    ts=list(ts)
    if not ts: return {"or":"false","and":"true","+":"0"}[op]
    if len(ts)==1: return ts[0]
    return "("+op+" "+" ".join(ts)+")"
names=["x"+str(i) for i in range(6)]
forms=[join("+",[v if k==1 else "(- "+v+")" for v,k in zip(names,row) if k])
       for row in M]
lex=join("or",[join("and",["(= "+names[j]+" 0)" for j in range(i)]+
                          ["(< "+names[i]+" 0)"]) for i in range(6)])

# Layered bit sets implement coordinatewise comparison of deficit vectors.
def encoding(delta):
    return sum(1<<(30*h+i) for i,k in enumerate(delta) for h in range(int(k)))
def deficit(v):
    return tuple(int(k) for k in np.maximum(0,-M@v))
def minimal(initial):
    sel=[]
    for mask,(cost,v,d) in sorted(initial.items(),key=lambda item:(item[0].bit_count(),item[1])):
        if not any(mask&g==g for g,_,_ in sel):
            sel.append((mask,v,d))
    return sel
pool={}
for v in product(range(-2,3),repeat=6):
    if v>=zero: continue
    d=deficit(v); mask=encoding(d); assert mask
    cand=(sum(abs(k) for k in v),v,d)
    if mask not in pool or cand<pool[mask]: pool[mask]=cand
for step in range(101):
    G=minimal(pool)
    # A missing decreasing move v has M_i v > -d_i on at least one
    # positive-deficit constraint for every move already in G.
    avoid=[join("or",["(> "+forms[i]+" "+str(-k)+")" for i,k in enumerate(d) if k])
           for _,_,d in G]
    v=solve(names,[lex]+avoid)
    if v is None: break
    d=deficit(v); mask=encoding(d)
    assert not any(mask&g==g for g,_,_ in G)
    pool[mask]=(sum(abs(k) for k in v),v,d)
else: raise RuntimeError("completion limit")
print("exact decreasing move cover: UNSAT; size",len(G),"completion additions",step,
      "max absolute coordinate",max(abs(z) for _,v,_ in G for z in v),flush=True)

inc={tuple(-k for k in v) for _,v,_ in G}
moves=sorted(inc|{v for _,v,_ in G})
V=np.array(moves,dtype=np.int64)
MV=V@M.T
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
shapes={tuple(sorted((zero,a,b))) for a,b in combinations(sorted(inc),2)}
shapes.update((zero,a,plus(a,b)) for a in inc for b in inc)
@cache
def height(v): return M@v
good=[]
for S0 in sorted(shapes):
    hs=np.array([height(v) for v in S0])
    d=-hs.min(axis=0)
    # With d as the componentwise smallest slack that fits this shape,
    # any fourth neighbor disqualifies EVERY anchor realizing the shape.
    if any(any(plus(v,moves[i]) not in S0
               for i in np.flatnonzero(np.all(MV+h+d>=0,axis=1)))
           for v,h in zip(S0,hs)):
        continue
    good.append(S0)
print("connected three-point patterns",len(shapes),"surviving minimal slack",len(good),
      "collinear",sum(all(a==2*b for a,b in zip(s[2],s[1])) for s in good),
      "deficit-height histogram",dict(Counter(max(-np.min([height(v) for v in s],axis=0))
                                              for s in good)),flush=True)

# Triangle symmetries preserve integer hive fibers; recenter at the
# lexicographic minimum after permuting barycentric coordinates.
from itertools import permutations
perms=[]
for perm in permutations(range(3)):
    def mv(p):
        r,j=p; b=(5-r,r-j,j)
        q=[b[i] for i in perm]
        return (q[1]+q[2],q[2])
    perms.append(tuple(idx[mv(p)] for p in K))
def canon(s):
    out=[]
    for perm in perms:
        tri=sorted(tuple(v[i] for i in perm) for v in s)
        out.append(tuple(tuple(x-y for x,y in zip(v,tri[0])) for v in tri))
    return min(out)
orbits=sorted({canon(s) for s in good})
print("triangle-symmetry orbits",len(orbits),"first patterns",orbits[:4],
      "elapsed",round(time.monotonic()-start,2),flush=True)
```
