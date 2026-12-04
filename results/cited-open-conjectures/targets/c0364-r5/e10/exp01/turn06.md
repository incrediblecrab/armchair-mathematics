```python
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import accumulate
from collections import Counter
import random, re, time
import numpy as np
from pysat.solvers import Minisat22

start=time.monotonic()
P,I,L,S=C.c_void_p,C.c_int,C.c_long,C.c_char_p
def library(name):
    lib=C.CDLL(find_library(name))
    def bind(fn,rt,*args):
        f=getattr(lib,fn); f.restype=rt; f.argtypes=list(args)
        return f
    return bind
isl=library("isl")
ctx=isl("isl_ctx_alloc",P)()
read=isl("isl_set_read_from_str",P,P,S)
free=isl("isl_set_free",P,P)
detect=isl("isl_set_detect_equalities",P,P)
subset=isl("isl_set_is_subset",I,P,P)
copy=isl("isl_set_copy",P,P)
minus=isl("isl_set_subtract",P,P,P)
sample=isl("isl_set_sample_point",P,P)
void=isl("isl_point_is_void",I,P)
coord=isl("isl_point_get_coordinate_val",P,P,I,I)
num=isl("isl_val_get_num_si",L,P)
vf=isl("isl_val_free",P,P); pf=isl("isl_point_free",P,P)
CB=C.CFUNCTYPE(I,P,P)
foreach=isl("isl_set_foreach_point",I,P,CB,P)
def coords(pt,k):
    row=[]
    for i in range(k):
        v=coord(pt,3,i); row.append(num(v)); vf(v)
    pf(pt)
    return row
def allpoints(p,k):
    out=[]
    @CB
    def visit(pt,_):
        out.append(coords(pt,k)); return 0
    z=foreach(p,visit,None); free(p)
    assert z==0
    return np.array(out,dtype=np.int64)
def one(p,k):
    pt=sample(p)
    assert pt
    v=void(pt); assert v in (0,1)
    if v: pf(pt); return None
    return coords(pt,k)

z3=library("z3")
mkcfg=z3("Z3_mk_config",P)
cfgparam=z3("Z3_set_param_value",None,P,S,S)
mkctx=z3("Z3_mk_context",P,P)
delcfg=z3("Z3_del_config",None,P)
delctx=z3("Z3_del_context",None,P)
mksol=z3("Z3_mk_solver",P,P)
sref=z3("Z3_solver_inc_ref",None,P,P)
load=z3("Z3_solver_from_string",None,P,P,S)
check=z3("Z3_solver_check",I,P,P)
getmodel=z3("Z3_solver_get_model",P,P,P)
mref=z3("Z3_model_inc_ref",None,P,P)
mkint=z3("Z3_mk_int_sort",P,P)
mksym=z3("Z3_mk_string_symbol",P,P,S)
mkvar=z3("Z3_mk_const",P,P,P,P)
evalm=z3("Z3_model_eval",C.c_bool,P,P,P,C.c_bool,C.POINTER(P))
aststr=z3("Z3_ast_to_string",S,P,P)
def smt(script,ids):
    cfg=mkcfg(); cfgparam(cfg,b"timeout",b"12000")
    c=mkctx(cfg); delcfg(cfg)
    try:
        sol=mksol(c); sref(c,sol)
        load(c,sol,script.encode()); z=check(c,sol)
        if z!=1: return z,None
        mdl=getmodel(c,sol); mref(c,mdl); sort=mkint(c)
        s=[0]*30
        for i in ids:
            ast=mkvar(c,mksym(c,("s"+str(i)).encode()),sort); val=P()
            assert evalm(c,mdl,ast,True,C.byref(val))
            s[i]=int(aststr(c,val))
        return 1,tuple(s)
    finally: delctx(c)

@cache
def layout(n):
    keys=[(r,j) for r in range(2,n) for j in range(1,r)]
    idx={v:i for i,v in enumerate(keys)}
    rh=[]; edges=[]; mat=[]; boundary=[]
    def add(a,b,c,d):
        v=((a,1),(b,1),(c,-1),(d,-1))
        rh.append(v); edges.append(tuple(sorted((a,b))))
        mat.append(tuple((idx[p],z) for p,z in v if p in idx))
        boundary.append(tuple((p,z) for p,z in v if p not in idx))
    for r in range(1,n+1):
        for j in range(1,r+1):
            if j<r:
                add((r,j),(r-1,j-1),(r,j-1),(r-1,j))
                add((r-1,j-1),(r-1,j),(r-2,j-1),(r,j))
            if j>=2: add((r-1,j-1),(r,j-1),(r-1,j-2),(r,j))
    return keys,rh,edges,mat,boundary
def offset(n,h):
    a,b,c=(tuple(accumulate(p+(0,)*(n-len(p)),initial=0)) for p in h)
    def val(r,j): return a[r] if j==0 else c[r] if r==j else a[n]+b[j]
    return tuple(sum(z*val(*p) for p,z in t) for t in layout(n)[4])
@cache
def expr(terms):
    return "0"+"".join(("+" if k==1 else "-")+"x"+str(i) for i,k in terms)
def poly(n,d,skip=0):
    keys,_,_,mt,_=layout(n)
    cond=[expr(a)+">="+str(-v) for i,(a,v) in enumerate(zip(mt,d))
          if not skip>>i&1 and (a or v<0)]
    txt="{ ["+",".join("x"+str(i) for i in range(len(keys)))+"]"+(
        " : "+" and ".join(cond) if cond else "")+" }"
    p=read(ctx,txt.encode()); assert p
    return p

keys,rh,edges,mat,_=layout(5)
ne=len(edges); assert ne==30
eq=[]
for p in keys:
    for axis in (0,1):
        w=[a[axis]+b[axis]-2*p[axis] if p in (a,b) else 0 for a,b in edges]
        ident=Counter()
        for v,terms in zip(w,rh):
            for q,z in terms: ident[q]+=v*z
        assert not any(ident.values()); eq.append(w)

def minimal(ms):
    keep=[]
    for m in sorted(set(ms),key=lambda x:(x.bit_count(),x)):
        if not any((g&m)==g for g in keep): keep.append(m)
    return keep
R={1<<i:tuple(w[i] for w in eq) for i in range(ne)}
for _ in eq:
    pos=[]; neg=[]; cand={}
    for m,x in R.items():
        if x[0]>0: pos.append((m,x))
        elif x[0]<0: neg.append((m,x))
        else: cand[m]=x[1:]
    for m,x in pos:
        for q,y in neg:
            if m|q not in cand:
                cand[m|q]=tuple(x[0]*b-y[0]*a for a,b in zip(x[1:],y[1:]))
    R={m:cand[m] for m in minimal(cand)}
rays=sorted(R); assert len(rays)==45
cnf=[[-k,i+1] for k,r in enumerate(rays,31) for i in range(ne) if r>>i&1]
cnf += [[-i-1]+[k for k,r in enumerate(rays,31) if r>>i&1] for i in range(ne)]
fine=[]
for a,b in layout(10)[2]:
    even=lambda p:not (p[0]%2 or p[1]%2)
    if not (even(a) or even(b)): fine.append(-1); continue
    if even(b): a,b=b,a
    e=tuple(sorted((tuple(v//2 for v in a),tuple(y-x//2 for x,y in zip(a,b)))))
    fine.append(edges.index(e))
assert Counter(fine)==Counter({-1:75,**{i:2 for i in range(ne)}})

@cache
def parts(s,n,k):
    if not s: return ((),)
    if not n: return ()
    return tuple((v,)+p for v in range(1,min(s,k)+1) for p in parts(s-v,n-1,v))
def lr(h,cap=4):
    a,b,c=h
    if sum(a)<sum(b): a,b=b,a
    if any(len(p)>len(c) or any(x>y for x,y in zip(p,c)) for p in (a,b)): return 0
    a=a+(0,)*(len(c)-len(a))
    cells=[(r,j) for r in range(len(c)) for j in range(c[r]-1,a[r]-1,-1)]
    idx={v:i for i,v in enumerate(cells)}
    nb=[(idx.get((r-1,j),-1),idx.get((r,j+1),-1)) for r,j in cells]
    word=[0]*len(cells); used=[0]*len(b)
    def visit(i):
        if i==len(cells): return 1
        up,rt=nb[i]; z=0
        for v in range(word[up]+1 if up>=0 else 0,(word[rt] if rt>=0 else len(b)-1)+1):
            if used[v]==b[v] or (v and used[v]==used[v-1]): continue
            word[i]=v; used[v]+=1
            z+=visit(i+1); used[v]-=1
            if z>=cap: return cap
        return z
    return visit(0)

seeds=[]
for s in range(9,15):
    for c in parts(s,5,s):
        if len(c)!=5: continue
        for k in range(1,s//2+1):
            for a in parts(k,4,k):
                for b in parts(s-k,4,k-k+k):
                    if k==s-k and a>b: continue
                    if lr((a,b,c))==3: seeds.append((a,b,c))
# Use the original upper bound on the second input, independently of k.
if len(seeds)!=208:
    seeds=[(a,b,c) for s in range(9,15) for c in parts(s,5,s) if len(c)==5
           for k in range(1,s//2+1) for a in parts(k,4,k) for b in parts(s-k,4,s-k)
           if (k!=s-k or a<=b) and lr((a,b,c))==3]
seeds.sort(); random.Random(261021921).shuffle(seeds)
assert len(seeds)==208 and seeds[33]==((3,1,1),(3,2,2,1),(5,3,2,2,1))
D=lambda h:tuple(tuple(v for x in p for v in (x,x)) for p in h)
M=np.zeros((6,ne),dtype=np.int64)
for j,items in enumerate(mat):
    for i,v in items: M[i,j]=v
W=2**np.arange(ne,dtype=np.int64)

def zsum(xs):
    if not xs: return "0"
    if len(xs)==1: return xs[0]
    return "(+ "+" ".join(xs)+")"
def signed(v,k):
    return v if k==1 else "(- "+v+")"
def deficit_cuts(d):
    X=allpoints(poly(5,tuple(v+2 for v in d)),6)
    deficits=-(X@M+np.array(d))
    a=(deficits>=1)@W; b=(deficits>=2)@W
    pairs=set((int(x),int(y)) for x,y in zip(a,b) if x)
    cuts=[]
    for x,y in sorted(pairs,key=lambda p:(p[0].bit_count()+p[1].bit_count(),p)):
        if not any(g&x==g and h&y==h for g,h in cuts): cuts.append((x,y))
    return cuts

def symbolic(dd,m,cuts,extra):
    ids=[i for i in range(ne) if m>>i&1]
    sv=lambda i:"s"+str(i)
    script=["(declare-const "+sv(i)+" Int)" for i in ids]
    script+=["(declare-const y"+str(i)+" Int)" for i in range(36)]
    cond=["(>= "+sv(i)+" 0)" for i in ids]
    for w in eq:
        t=[signed(sv(i),w[i]) for i in ids if w[i]]
        if t: cond.append("(= "+zsum(t)+" 0)")
    for lo,hi in cuts:
        if lo&m==lo:
            t=["(< "+sv(i)+" "+str(1+((hi>>i)&1))+")" for i in ids if lo>>i&1]
            cond.append("(or "+" ".join(t)+")")
    for delta in extra:
        if all(not x or m>>i&1 for i,x in enumerate(delta)):
            cond.append("(or "+" ".join("(< "+sv(i)+" "+str(delta[i])+")"
                                      for i in ids if delta[i])+")")
    violated=[]
    for d,terms,f in zip(dd,layout(10)[3],fine):
        base=zsum([str(d)]+[signed("y"+str(i),v) for i,v in terms])
        if f>=0 and m>>f&1:
            cond.append("(>= (+ "+base+" "+sv(f)+") 0)")
            violated.append("(< "+base+" 0)")
        else: cond.append("(>= "+base+" 0)")
    if not violated: return -1,None
    cond.append("(or "+" ".join(violated)+")")
    return smt("\n".join(script+["(assert "+q+")" for q in cond]),ids)

indices=[33,35,43,52,84,103,120,143,174,178,183]
stats=Counter(); unresolved=[]
for bi in indices:
    h=seeds[bi]; d=offset(5,h); dd=offset(10,D(h))
    assert lr(D(h),7)==6
    base=detect(poly(5,d)); base2=detect(poly(10,dd))
    cuts=deficit_cuts(d); extra=[]; local=Counter()
    with Minisat22(bootstrap_with=cnf) as sat:
        for x,y in cuts:
            if not y: sat.add_clause([-i-1 for i in range(ne) if x>>i&1])
        sat.set_phases(list(range(1,76)))
        def model(): return sum(1<<(v-1) for v in sat.get_model() if 1<=v<=ne)
        while sat.solve():
            m=model()
            for i in range(ne):
                if not m>>i&1 and sat.solve(assumptions=[k+1 for k in range(ne) if m>>k&1]+[i+1]):
                    m=model()
            skip=sum(1<<j for j,f in enumerate(fine) if f>=0 and m>>f&1)
            p=poly(10,dd,skip); result=subset(p,base2); free(p)
            assert result in (0,1)
            if result: local["stable support boxes"]+=1
            else:
                while True:
                    z,s=symbolic(dd,m,cuts,extra)
                    if z==-1:
                        local["balanced integer UNSAT boxes"]+=1; break
                    if z==0:
                        unresolved.append((bi,hex(m),"unknown")); break
                    x=one(minus(poly(5,tuple(a+b for a,b in zip(d,s))),copy(base)),6)
                    if x is None:
                        print("CANDIDATE effective slack, not yet a partition certificate:",h,s,flush=True)
                        raise SystemExit
                    delta=tuple(max(0,-v) for v in (np.array(x)@M+np.array(d)).tolist())
                    assert any(delta) and all(a<=b for a,b in zip(delta,s))
                    extra.append(delta); local["refining coarse witnesses"]+=1
            sat.add_clause([i+1 for i in range(ne) if not m>>i&1])
    free(base); free(base2); stats.update(local)
    print("seed",bi,"cuts by max deficit",dict(Counter(1+bool(y) for x,y in cuts)),
          "certificates",dict(local),"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235: break
print("FINAL through",bi,"totals",dict(stats),"unresolved boxes",unresolved,flush=True)
```
