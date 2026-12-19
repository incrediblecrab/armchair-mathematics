```python
from pathlib import Path
from tempfile import mkdtemp
import sys
work = Path(mkdtemp(prefix="lr_margin2_", dir=".")).resolve()
src = r'''
from itertools import combinations
from functools import cache
from collections import defaultdict, Counter
import ctypes as ct
from ctypes.util import find_library
import numpy as np

L = (25,23,21,20,11,10,1,0)
N = (28,26,25,23,21,19,10,9)
n = 8

@cache
def rigid(a,b,c):
    if any(x>z or y>z for x,y,z in zip(a,b,c)):
        return False
    r = len(a)
    cells = [(i,j) for i in range(r) for j in range(c[i]-1,a[i]-1,-1)]
    used, grid = [0]*r, {}
    def go(t):
        if t==len(cells):
            return 1
        i,j=cells[t]
        count=0
        for k in range(grid.get((i-1,j),-1)+1,grid.get((i,j+1),r-1)+1):
            if used[k]==b[k] or (k and used[k]==used[k-1]):
                continue
            used[k]+=1
            grid[i,j]=k
            count+=go(t+1)
            del grid[i,j]
            used[k]-=1
            if count>=2:
                break
        return count
    return go(0)==1

@cache
def forms():
    total=0
    kept=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        P={I:tuple(i-j for j,i in reversed(list(enumerate(I)))) for I in S}
        D=defaultdict(list)
        for I in S:
            D[sum(P[I])].append(I)
        rows=set()
        for I in S:
            for J in S:
                for K in D[sum(P[I])+sum(P[J])]:
                    if rigid(P[I],P[J],P[K]):
                        total+=1
                        rows.add(tuple(-i for i in I)+K+(int(0 in J),sum(j<3 for j in J)))
        # A componentwise smaller row has a smaller margin on every dominant
        # input, including a seed remainder, regardless of ties in its parts.
        A=np.array(sorted(rows),dtype=np.int16)
        for h in A:
            if np.count_nonzero(np.all(A<=h,axis=1))==1:
                kept.append((tuple(map(int,-h[:r])),tuple(map(int,h[r:2*r])),int(h[-2]),int(h[-1])))
    assert total==8499
    return kept

def H(h,l,p,q,v):
    I,K,a,b=h
    return sum(l[i] for i in I)+a*p+b*q-sum(v[k] for k in K)

def seeds():
    for size,sp,sq in [(5,2,1),(6,0,2)]:
        for S in combinations(range(8),size):
            l=tuple(sum(s>i for s in S) for i in range(8))
            v=tuple(x+int(i in S) for i,x in enumerate(l))
            yield l,sp,sq,v

Z=ct.CDLL(find_library("z3"))
ptr=ct.c_void_p
def api(name,ret,*args):
    f=getattr(Z,"Z3_"+name)
    f.restype=ret
    f.argtypes=list(args)
    return f
cfg=api("mk_config",ptr)
param=api("set_param_value",None,ptr,ct.c_char_p,ct.c_char_p)
context=api("mk_context",ptr,ptr)
delcfg=api("del_config",None,ptr)
delctx=api("del_context",None,ptr)
mk_solver=api("mk_solver",ptr,ptr)
incsolver=api("solver_inc_ref",None,ptr,ptr)
parse=api("solver_from_string",None,ptr,ptr,ct.c_char_p)
check=api("solver_check",ct.c_int,ptr,ptr)
reason=api("solver_get_reason_unknown",ct.c_char_p,ptr,ptr)
model=api("solver_get_model",ptr,ptr,ptr)
incmodel=api("model_inc_ref",None,ptr,ptr)
symbol=api("mk_string_symbol",ptr,ptr,ct.c_char_p)
ints=api("mk_int_sort",ptr,ptr)
const=api("mk_const",ptr,ptr,ptr,ptr)
evaluate=api("model_eval",ct.c_bool,ptr,ptr,ptr,ct.c_bool,ct.POINTER(ptr))
number=api("get_numeral_string",ct.c_char_p,ptr,ptr)

def solve(script,names,ms=20000):
    c=cfg()
    param(c,b"timeout",str(ms).encode())
    ctx=context(c)
    delcfg(c)
    try:
        s=mk_solver(ctx)
        incsolver(ctx,s)
        parse(ctx,s,script.encode())
        res=check(ctx,s)
        if res==-1:
            return "unsat",None
        if res==0:
            return reason(ctx,s).decode(),None
        m=model(ctx,s)
        incmodel(ctx,m)
        sort=ints(ctx)
        vals={}
        for name in names:
            v=const(ctx,symbol(ctx,name.encode()),sort)
            out=ptr()
            assert evaluate(ctx,m,v,True,ct.byref(out))
            vals[name]=int(number(ctx,out))
        return "sat",vals
    finally:
        delctx(ctx)

ls=["l"+str(i) for i in range(8)]
vs=["v"+str(i) for i in range(8)]
names=ls+["p","q"]+vs
def plus(xs):
    return "(+ "+" ".join(xs)+")" if xs else "0"
def dis(xs):
    return "(or "+" ".join(xs)+")" if xs else "false"
def base(residual=True,exact=True):
    F=forms()
    decl=["(declare-const %s Int)"%x for x in names]
    cons=["(= l7 0)","(>= v7 0)","(>= p 1)","(>= q 2)"]
    for row in (ls,vs):
        cons+=["(> %s %s)"%(x,y) for x,y in zip(row,row[1:])]
    cons.append("(= %s %s)"%(plus(ls+["p","(* 3 q)"]),plus(vs)))
    for j,(I,K,a,b) in enumerate(F):
        pos=[ls[i] for i in I]+["p"]*a+["q"]*b
        decl.append("(define-fun h%d () Int (- %s %s))"%(j,plus(pos),plus([vs[i] for i in K])))
        cons.append("(>= h%d 2)"%j)
    if exact:
        cons.append(dis(["(= h%d 2)"%j for j in range(len(F))]))
    if residual:
        for sd in seeds():
            vals=[H(h,*sd) for h in F]
            bad=["(< h%d %d)"%(j,v) for j,v in enumerate(vals) if v>2]
            if sd[1]==2:
                bad.append("(< p 2)")
            cons.append(dis(bad))
    return "\n".join(decl+["(assert %s)"%x for x in cons])+"\n"
def unpack(d):
    return tuple(d[i] for i in ls),d["p"],d["q"],tuple(d[i] for i in vs)
'''
(work/"lr.py").write_text(src)
sys.path.insert(0,str(work))
import lr
F=lr.forms()
print("module directory:",work,flush=True)
print("undominated Horn forms by rank:",sorted(lr.Counter(len(h[0]) for h in F).items()),flush=True)
control=(lr.L,2,16,lr.N)
assert min(lr.H(h,*control) for h in F)==2
seedblocks=[]
for sd in lr.seeds():
    seedblocks.append(sum(lr.H(h,*sd)>2 for h in F))
    assert any(lr.H(h,*sd)>lr.H(h,*control) for h in F)
print("strictly relevant blocker terms per seed: min/max/total",
      min(seedblocks),max(seedblocks),sum(seedblocks),flush=True)
B=lr.base()
for tag,extra in [("p=1","(assert (= p 1))"),("p>=2","(assert (>= p 2))")]:
    status,d=lr.solve(B+extra,lr.names,45000)
    print(tag,status,flush=True)
    if d:
        obj=lr.unpack(d)
        assert min(lr.H(h,*obj) for h in F)==2
        assert all(obj[1]<sd[1] or any(lr.H(h,*sd)>lr.H(h,*obj) for h in F) for sd in lr.seeds())
        print("unbounded residual witness",obj,flush=True)
```
