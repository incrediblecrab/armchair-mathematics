```python
import ctypes as ct
import ctypes.util
import itertools as it
import re
import time
import numpy as np

# Independent unbounded check: use only the two base differences as variables.
# The tightest possible slack for a projected rhombus k is -min_j k.H_j.
sites = [(2,2),(3,2),(2,3),(3,3)]
pts = {(i,j) for i in range(9) for j in range(9-i)}
rows = []
for a,b in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for o in pts:
        x = tuple(i+j for i,j in zip(o,a))
        y = tuple(i+j for i,j in zip(o,b))
        z = tuple(i+j for i,j in zip(x,b))
        if {x,y,z} <= pts:
            rows.append(tuple(int(s==x)+int(s==y)-int(s==o)-int(s==z) for s in sites))
K = np.array(sorted(set(rows)-{(0,0,0,0)}))
F = np.array([[1,0,0,0],[0,1,0,0],[-1,-1,0,0]])
dirs = np.array(sorted((d for d in it.product(range(-3,4),repeat=4) if any(d)),
                       key=lambda d:(sum(map(abs,d)),d)))
KD = dirs @ K.T

lib=ct.CDLL(ctypes.util.find_library("z3"))
def sig(k,r,*args):
    f=getattr(lib,k); f.argtypes=list(args); f.restype=r
    return f
p=ct.c_void_p; c=ct.c_char_p
mkcfg=sig("Z3_mk_config",p); delcfg=sig("Z3_del_config",None,p)
mkctx=sig("Z3_mk_context",p,p); delctx=sig("Z3_del_context",None,p)
ev=sig("Z3_eval_smtlib2_string",c,p,c)
cfg=mkcfg(); ctx=mkctx(cfg); delcfg(cfg)
def run(t): return ev(ctx,t.encode()).decode().strip()
def lit(a): return str(int(a)) if a>=0 else f"(- {-int(a)})"
def lin(row,names):
    z=[v if a==1 else f"(- {v})" if a==-1 else f"(* {lit(a)} {v})"
       for v,a in zip(names,row) if a]
    return "0" if not z else z[0] if len(z)==1 else "(+ "+" ".join(z)+")"
def group(op,terms):
    if not terms: return "true" if op=="and" else "false"
    return terms[0] if len(terms)==1 else "("+op+" "+" ".join(terms)+")"
names=[f"x{i}" for i in range(8)]
I=np.eye(8,dtype=int)
H=np.array([np.zeros((4,8),int),I[:4],I[4:]])
def form(k,i,j): return lin(k@(H[i]-H[j]),names)
init=["(set-option :timeout 5000)","(set-logic QF_LIA)"]
init += [f"(declare-const {n} Int)" for n in names]
for i in range(3):
    for j in range(3):
        if j!=i: init.append(f"(assert (>= {form(F[i],i,j)} 1))")
assert not run("\n".join(init))
def block(i,d):
    # To avoid a fourth: H_i+d must equal another vertex, or have a
    # projected row strictly below all three vertices' row values.
    alt=[]
    for j in range(3):
        if i!=j and F[i]@d<0 and F[j]@d>0:
            alt.append(group("and",[f"(= {lin(row,names)} {lit(k)})"
                                    for row,k in zip(H[j]-H[i],d)]))
    for k in K:
        if k@d>=0: continue
        alt.append(group("and",[f"(<= {form(k,i,j)} {lit(-k@d-1)})"
                                for j in range(3) if j!=i]))
    return group("or",alt)
def values():
    text=run("(get-value ("+" ".join(names)+"))")
    vals={k:(-int(b) if b else int(c)) for k,b,c in
          re.findall(r"\((x\d+)\s+(?:\(-\s+(\d+)\)|(\d+))\)",text)}
    return np.array([vals[n] for n in names])
def check(ind):
    return run("(check-sat-assuming ("+" ".join(f"a{j}" for j in ind)+"))")

saved=[]; seen=set(); start=time.monotonic()
while time.monotonic()-start<145:
    res=check(range(len(saved)))
    if res!="sat": break
    T=(H@values()).reshape(3,4)
    KT=T@K.T; lb=KT.min(axis=0)
    candidates=[]
    for i in range(3):
        good=np.all(KT[i]+KD>=lb,axis=1)
        for t in T: good &= np.any(dirs!=t-T[i],axis=1)
        inds=np.flatnonzero(good)
        if len(inds):
            k=int(inds[0])
            candidates.append((sum(abs(dirs[k])),k,i))
    assert candidates, ("uncovered integral triangle",T.tolist())
    _,k,i=min(candidates)
    d=tuple(map(int,dirs[k]))
    assert (i,d) not in seen
    seen.add((i,d)); j=len(saved); saved.append((i,d))
    assert not run(f"(declare-const a{j} Bool)\n(assert (=> a{j} {block(i,np.array(d))}))")
else:
    res="time budget"
print("Unbounded eight-variable test:",res,"templates accumulated:",len(saved),flush=True)
if res=="unsat":
    keep=list(range(len(saved)))
    for j in reversed(keep.copy()):
        if time.monotonic()-start>210: break
        trial=[k for k in keep if k!=j]
        if check(trial)=="unsat": keep=trial
    assert check(keep)=="unsat"
    print("Sufficient list (base vertex 1,2,3; added offset in site order p,q,r,s):",
          [(i+1,d) for i,d in (saved[k] for k in keep)],flush=True)
    print("Exact projected nonzero rows K:",K.tolist(),flush=True)
delctx(ctx)
```
