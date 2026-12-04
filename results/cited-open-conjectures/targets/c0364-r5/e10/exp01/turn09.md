```python
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import product, permutations, combinations
from collections import Counter
import time, numpy as np

start=time.monotonic()
@cache
def layout(n):
    keys=tuple((r,j) for r in range(2,n) for j in range(1,r))
    rh=[]
    for r in range(1,n+1):
        for j in range(1,r+1):
            if j<r:
                rh.extend([((r,j),(r-1,j-1),(r,j-1),(r-1,j)),
                           ((r-1,j-1),(r-1,j),(r-2,j-1),(r,j))])
            if j>=2: rh.append(((r-1,j-1),(r,j-1),(r-1,j-2),(r,j)))
    M=np.array([[sum(z for p,z in zip(t,(1,1,-1,-1)) if p==q)
                 for q in keys] for t in rh],dtype=np.int64)
    return keys,rh,M
K,rh,M=layout(5); _,rh2,N=layout(10)
edges=[tuple(sorted(t[:2])) for t in rh]
eq=np.array([[a[j]+b[j]-2*p[j] if p in (a,b) else 0 for a,b in edges]
             for p in K for j in range(2)])
fine=[]
for a,b,_,_ in rh2:
    even=lambda v:not any(k%2 for k in v)
    if not (even(a) or even(b)): fine.append(-1); continue
    if even(b): a,b=b,a
    e=tuple(sorted((tuple(k//2 for k in a),tuple(y-x//2 for x,y in zip(a,b)))))
    fine.append(edges.index(e))
assert Counter(fine)==Counter({-1:75,**{i:2 for i in range(30)}})

def encode(v):
    return sum(1<<(30*h+i) for i in np.flatnonzero(v)
               for h in range(int(v[i])) for i in (int(i),))
def mins(pool):
    out=[]
    for m in sorted(pool,key=lambda v:(v.bit_count(),v)):
        if not any((g&m)==g for g in out): out.append(m)
    return out
zero=(0,)*6
pool={}
for v in product(range(-2,3),repeat=6):
    if v>=zero: continue
    g=encode(np.maximum(0,-M@v))
    x=(sum(map(abs,v)),v)
    if g not in pool or x<pool[g]: pool[g]=x
G=[pool[g][1] for g in mins(pool)]
assert len(G)==133
inc={tuple(-k for k in v) for v in G}
moves=sorted(inc|set(G)); V=np.array(moves); MV=V@M.T
def plus(a,b): return tuple(x+y for x,y in zip(a,b))
shapes={tuple(sorted((zero,a,b))) for a,b in combinations(sorted(inc),2)}
shapes.update((zero,a,plus(a,b)) for a in inc for b in inc)
@cache
def height(v): return M@v
perms=[]
for perm in permutations(range(3)):
    def mv(p):
        r,j=p; z=(5-r,r-j,j); a,b,c=(z[i] for i in perm)
        return b+c,c
    perms.append(tuple(K.index(mv(p)) for p in K))
def canon(s):
    out=[]
    for p in perms:
        w=sorted(tuple(v[i] for i in p) for v in s)
        out.append(tuple(tuple(a-b for a,b in zip(v,w[0])) for v in w))
    return min(out)
orbits=set()
for t in shapes:
    hs=np.array([height(v) for v in t]); d=-hs.min(axis=0)
    if not any(any(plus(v,moves[i]) not in t
                   for i in np.flatnonzero(np.all(MV+h+d>=0,axis=1)))
               for v,h in zip(t,hs)):
        orbits.add(canon(t))
orbits=sorted(orbits); assert len(orbits)==87

P,I,L,S=C.c_void_p,C.c_int,C.c_long,C.c_char_p
def library(name,prefix):
    lib=C.CDLL(find_library(name))
    def bind(n,rt,*args):
        f=getattr(lib,prefix+n); f.restype=rt; f.argtypes=list(args); return f
    return bind
isl=library("isl","isl_")
ic=isl("ctx_alloc",P)()
read=isl("set_read_from_str",P,P,S)
free=isl("set_free",P,P)
pf=isl("point_free",P,P)
coord=isl("point_get_coordinate_val",P,P,I,I)
num=isl("val_get_num_si",L,P); vf=isl("val_free",P,P)
CB=C.CFUNCTYPE(I,P,P)
foreach=isl("set_foreach_point",I,P,CB,P)
def rows(A,prefix):
    return [[(prefix+str(i),int(v)) for i,v in enumerate(row) if v] for row in A]
def iexpr(v):
    return "0"+"".join(("+" if k==1 else "-")+name for name,k in v)
iy=[iexpr(v) for v in rows(N,"y")]
def fine_points(s):
    cond=[q+">="+str(-s[i] if i>=0 else 0) for i,q in zip(fine,iy)]
    txt="{ ["+",".join("y"+str(i) for i in range(36))+"] : "+" and ".join(cond)+" }"
    p=read(ic,txt.encode()); assert p
    out=[]
    @CB
    def visit(pt,_):
        a=[]
        for i in range(36):
            v=coord(pt,3,i); a.append(num(v)); vf(v)
        pf(pt); out.append(tuple(a)); return 0
    z=foreach(p,visit,None); free(p); assert z==0
    return out

z3=library("z3","Z3_")
cfg=z3("mk_config",P); param=z3("set_param_value",None,P,S,S)
mkc=z3("mk_context",P,P); dc=z3("del_context",None,P); dcfg=z3("del_config",None,P)
mks=z3("mk_solver",P,P); sr=z3("solver_inc_ref",None,P,P)
load=z3("solver_from_string",None,P,P,S); check=z3("solver_check",I,P,P)
model=z3("solver_get_model",P,P,P); mr=z3("model_inc_ref",None,P,P)
sort=z3("mk_int_sort",P,P); sym=z3("mk_string_symbol",P,P,S)
var=z3("mk_const",P,P,P,P); ev=z3("model_eval",C.c_bool,P,P,P,C.c_bool,C.POINTER(P))
show=z3("ast_to_string",S,P,P)
def join(op,v):
    v=list(v)
    return ({"and":"true","or":"false","+":"0"}[op] if not v else
            v[0] if len(v)==1 else "("+op+" "+" ".join(v)+")")
def linear(v): return join("+",[n if k==1 else "(- "+n+")" for n,k in v])
sn=["s"+str(i) for i in range(30)]; yn=["y"+str(i) for i in range(36)]
fy=[linear(v) for v in rows(N,"y")]
def solve(cond,with_y=False,timeout=2400):
    c0=cfg(); param(c0,b"timeout",str(timeout).encode()); c=mkc(c0); dcfg(c0)
    try:
        sol=mks(c); sr(c,sol)
        txt="\n".join(["(declare-const "+n+" Int)" for n in sn+(yn if with_y else [])]
                      +["(assert "+q+")" for q in cond])
        load(c,sol,txt.encode()); z=check(c,sol)
        if z!=1: return z,None
        md=model(c,sol); mr(c,md); k=sort(c); s=[]
        for n in sn:
            a=var(c,sym(c,n.encode()),k); v=P()
            assert ev(c,md,a,True,C.byref(v)); s.append(int(show(c,v)))
        return 1,tuple(s)
    finally: dc(c)

balance=["(= "+linear(row)+" 0)" for row in rows(eq,"s")]
finecond=["(>= "+q+" 0)" if i<0 else "(>= (+ "+q+" "+sn[i]+") 0)"
          for q,i in zip(fy,fine)]
def coarse(shape):
    d=-np.min([height(v) for v in shape],axis=0)
    pool={}
    # The complete decreasing move cover connects every fixed-boundary
    # fiber. Excluding all outside neighbors of these three points
    # therefore enforces exactly these three, not just at least three.
    for v in shape:
        neigh=MV+height(v)
        for j,w in enumerate(moves):
            if plus(v,w) in shape: continue
            g=np.maximum(0,-neigh[j]-d)
            pool[encode(g)]=g
    cond=balance+["(>= "+n+" "+str(k)+")" for n,k in zip(sn,d)]
    for m in mins(pool):
        g=pool[m]
        cond.append(join("or",["(< "+sn[i]+" "+str(g[i]+d[i])+")"
                               for i in np.flatnonzero(g)]))
    return cond
def need(y):
    f=N@y
    req=[0]*30
    for v,i in zip(f,fine):
        if i>=0: req[i]=max(req[i],-int(v))
        else: assert v>=0
    return tuple(req)
def present(req):
    return join("and",["(>= "+sn[i]+" "+str(k)+")" for i,k in enumerate(req) if k])

def classify(shape):
    cond=coarse(shape); seen=set(); exclusions=[]; tested=0
    z,s=solve(cond)
    if z==-1: return "unrealizable",0,0
    if z==0: return "unknown base",0,0
    for _ in range(24):
        ys=fine_points(s); tested+=1
        if len(ys)>=7:
            print("CANDIDATE coarse pattern",shape,"integrable anchor slack",s,
                  "exact enumerated fine count",len(ys),flush=True)
            return "candidate",tested,len(ys)
        assert len(ys)>=5 and not set(ys)<=seen
        seen.update(ys)
        # A fine point is outside this entire sample fiber iff it
        # violates at least one of the sample's coarse-half-edge bounds.
        exclusions.append(join("or",["(< "+q+" "+str(-s[i])+")"
                                     for q,i in zip(fy,fine) if i>=0]))
        z,s=solve(cond+finecond+exclusions,True)
        if z==0: return "unknown fine union",tested,len(seen)
        if z==-1:
            if len(seen)<=6: return "covered",tested,len(seen)
            many="(>= "+join("+",["(ite "+present(need(y))+" 1 0)" for y in seen])+" 7)"
            z,s=solve(cond+[many])
            if z==-1: return "covered",tested,len(seen)
            if z==0: return "unknown joint",tested,len(seen)
            ys=fine_points(s)
            assert len(ys)>=7
            print("JOINT CANDIDATE",shape,s,len(ys),flush=True)
            return "candidate",tested,len(ys)
    return "more union work",tested,len(seen)

stats=Counter(); todo=[]; sizes=Counter()
for i,shape in enumerate(orbits):
    status,n,k=classify(shape); stats[status]+=1
    if status=="covered": sizes[n,k]+=1
    elif status!="unrealizable": todo.append((i,status))
    if status=="candidate": break
    if i<4 or (i+1)%10==0:
        print("orbits",i+1,"last",(status,n,k),"totals",dict(stats),
              "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235: break
print("FINAL through orbit",i,"classified",dict(stats),"sample/union sizes",dict(sizes),
      "pending within prefix",todo,flush=True)
```
