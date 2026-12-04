```python
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import product, permutations, combinations
from collections import Counter
import numpy as np
import time

start = time.monotonic()

@cache
def layout(n):
    keys = [(r,j) for r in range(2,n) for j in range(1,r)]
    rh = []
    for r in range(1,n+1):
        for j in range(1,r+1):
            if j<r:
                rh.extend([((r,j),(r-1,j-1),(r,j-1),(r-1,j)),
                           ((r-1,j-1),(r-1,j),(r-2,j-1),(r,j))])
            if j>=2:
                rh.append(((r-1,j-1),(r,j-1),(r-1,j-2),(r,j)))
    mat = np.array([[sum(z for p,z in zip(t,(1,1,-1,-1)) if p==q)
                     for q in keys] for t in rh],dtype=np.int64)
    return keys,rh,mat

K,rh,M = layout(5)
K2,rh2,N = layout(10)
edges = [tuple(sorted(t[:2])) for t in rh]
E = np.array([[a[j]+b[j]-2*p[j] if p in (a,b) else 0 for a,b in edges]
              for p in K for j in range(2)])
fine = []
for a,b,_,_ in rh2:
    even = lambda v: not any(k%2 for k in v)
    if not (even(a) or even(b)):
        fine.append(-1)
        continue
    if even(b):
        a,b = b,a
    e = tuple(sorted((tuple(k//2 for k in a),tuple(y-x//2 for x,y in zip(a,b)))))
    fine.append(edges.index(e))

def encode(v):
    return sum(1<<(30*h+int(i)) for i in np.flatnonzero(v) for h in range(int(v[i])))

def mins(pool):
    out = []
    for m in sorted(pool,key=lambda v:(v.bit_count(),v)):
        if not any((g&m)==g for g in out):
            out.append(m)
    return out

zero = (0,)*6
pool = {}
for v in product(range(-2,3),repeat=6):
    if v>=zero:
        continue
    g = encode(np.maximum(0,-M@v))
    x = (sum(map(abs,v)),v)
    if g not in pool or x<pool[g]:
        pool[g] = x
G = [pool[g][1] for g in mins(pool)]
assert len(G)==133
inc = {tuple(-k for k in v) for v in G}
moves = sorted(inc|set(G))
MV = np.array(moves)@M.T

def plus(a,b): return tuple(x+y for x,y in zip(a,b))

shapes = {tuple(sorted((zero,a,b))) for a,b in combinations(sorted(inc),2)}
shapes.update((zero,a,plus(a,b)) for a in inc for b in inc)
@cache
def height(v): return M@v
perms = []
for perm in permutations(range(3)):
    def mv(p):
        r,j=p
        z=(5-r,r-j,j)
        a,b,c=(z[i] for i in perm)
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
orbits=sorted(orbits)
assert len(orbits)==87

P,I,L,S = C.c_void_p,C.c_int,C.c_long,C.c_char_p
def library(name,prefix):
    lib = C.CDLL(find_library(name))
    def bind(n,rt,*args):
        f=getattr(lib,prefix+n); f.restype=rt; f.argtypes=list(args)
        return f
    return bind
z3=library("z3","Z3_")
cfg=z3("mk_config",P); param=z3("set_param_value",None,P,S,S)
mkc=z3("mk_context",P,P); dc=z3("del_context",None,P); dcfg=z3("del_config",None,P)
mks=z3("mk_solver",P,P); sr=z3("solver_inc_ref",None,P,P)
load=z3("solver_from_string",None,P,P,P if False else S)
check=z3("solver_check",I,P,P)
model=z3("solver_get_model",P,P,P); mr=z3("model_inc_ref",None,P,P)
sort=z3("mk_int_sort",P,P); sym=z3("mk_string_symbol",P,P,S)
var=z3("mk_const",P,P,P,P)
ev=z3("model_eval",C.c_bool,P,P,P,C.c_bool,C.POINTER(P))
show=z3("ast_to_string",S,P,P)
def join(op,v):
    v=list(v)
    return ({"and":"true","or":"false","+":"0"}[op] if not v else
            v[0] if len(v)==1 else "("+op+" "+" ".join(v)+")")
def solve(names,cond):
    c0=cfg(); param(c0,b"timeout",b"10000"); c=mkc(c0); dcfg(c0)
    try:
        sol=mks(c); sr(c,sol)
        txt="\n".join(["(declare-const "+n+" Int)" for n in names]+
                      ["(assert "+q+")" for q in cond])
        load(c,sol,txt.encode()); z=check(c,sol)
        if z==-1: return None
        if z!=1: raise RuntimeError("SMT result unknown")
        md=model(c,sol); mr(c,md); k=sort(c); out=[]
        for n in names:
            a=var(c,sym(c,n.encode()),k); v=P()
            assert ev(c,md,a,True,C.byref(v))
            t=show(c,v).decode()
            out.append(-int(t[3:-1]) if t.startswith("(- ") else int(t))
        return np.array(out,dtype=np.int64)
    finally: dc(c)

isl=library("isl","isl_")
ic=isl("ctx_alloc",P)()
read=isl("set_read_from_str",P,P,S); free=isl("set_free",P,P)
pf=isl("point_free",P,P); coord=isl("point_get_coordinate_val",P,P,I,I)
num=isl("val_get_num_si",L,P); vf=isl("val_free",P,P)
CB=C.CFUNCTYPE(I,P,P)
foreach=isl("set_foreach_point",I,P,CB,P)
def iexpr(a):
    return "0"+"".join(("+" if a[i]==1 else "-")+"y"+str(i) for i in np.flatnonzero(a))
fy=[iexpr(row) for row in N]
def finepts(h):
    cond=[q+">="+str(-h[i] if i>=0 else 0) for i,q in zip(fine,fy)]
    txt="{ ["+",".join("y"+str(i) for i in range(36))+"] : "+" and ".join(cond)+" }"
    p=read(ic,txt.encode()); assert p
    out=[]
    @CB
    def visit(pt,_):
        a=[]
        for i in range(36):
            v=coord(pt,3,i); a.append(num(v)); vf(v)
        pf(pt); out.append(a); return 0
    z=foreach(p,visit,None); free(p); assert z==0
    return np.array(out,dtype=np.int64)
def lin(row,names):
    return join("+",[(names[i] if row[i]==1 else "(- "+names[i]+")")
                     for i in np.flatnonzero(row)])
def balance(names):
    return ["(= "+lin(w,names)+" 0)" for w in E]
H=["h"+str(i) for i in range(30)]
U=["u"+str(i) for i in range(30)]
def cuts(shape,d):
    pool={}
    for v in shape:
        for i,w in enumerate(moves):
            if plus(v,w) not in shape:
                g=np.maximum(0,-height(v)-MV[i]-d)
                pool[encode(g)]=g
    return [pool[q] for q in mins(pool)]
def outside(g,d):
    return join("or",["(< "+H[i]+" "+str(g[i]+d[i])+")" for i in np.flatnonzero(g)])

def integrate(s):
    V={(0,0):0,(1,0):0,(1,1):0}
    while len(V)<21:
        old=len(V)
        for t,k in zip(rh,s):
            term=tuple(zip(t,(1,1,-1,-1)))
            missing=[(p,z) for p,z in term if p not in V]
            if len(missing)==1:
                p,z=missing[0]
                V[p]=z*(int(k)-sum(w*V[q] for q,w in term if q in V))
        assert old<len(V)
    assert all(sum(z*V[p] for p,z in zip(t,(1,1,-1,-1)))==k for t,k in zip(rh,s))
    a=[V[r,0]-V[r-1,0] for r in range(1,6)]
    b=[V[5,j]-V[5,j-1] for j in range(1,6)]
    c=[V[r,r]-V[r-1,r-1] for r in range(1,6)]
    def norm(p,k):
        p=[v-k for v in p]
        assert min(p)>=0 and p==sorted(p,reverse=True)
        return tuple(v for v in p if v)
    return norm(a,a[-1]),norm(b,b[-1]),norm(c,a[-1]+b[-1])

stats=Counter(); delays=[]; linear=[]; limit=0
for oi,shape in enumerate(orbits):
    d=-np.min([height(v) for v in shape],axis=0)
    gs=cuts(shape,d)
    cond=balance(H)+["(>= "+n+" "+str(k)+")" for n,k in zip(H,d)]
    cond += [outside(g,d) for g in gs]
    h=solve(H,cond)
    if h is None:
        stats["unrealizable"]+=1
        continue
    # Previous exhaustive upper bound was six, with a six-point union for
    # each orbit. Independently test whether all six are always present.
    ys=finepts(h)
    assert len(ys) in (5,6)
    if len(ys)==6:
        need=np.zeros(30,dtype=np.int64)
        for a,i in zip(np.min(ys@N.T,axis=0),fine):
            if i>=0: need[i]=max(need[i],-a)
        miss=join("or",["(< "+H[i]+" "+str(need[i])+")" for i in np.flatnonzero(need>d)])
        h5=solve(H,cond+[miss])
        if h5 is not None:
            assert len(finepts(h5))==5
            linear.append((oi,integrate(h5)))
        else:
            stats["six on entire orbit"]+=1
    else:
        linear.append((oi,integrate(h)))
    # h = seed slack + direction slack at t=1. The seed contains the
    # shape iff h-u>=d; since h has exactly three, so does the seed.
    # A finite threshold >1 needs a cut g missed by h but reachable
    # eventually: each deficient coordinate must have positive u_i.
    # Such a cut necessarily has some g_i>=2, since h_i>=d_i+u_i.
    hard=[g for g in gs if int(max(g))>=2]
    limit=max(limit,max(int(max(g)) for g in gs))
    if not hard:
        stats["no delayed cut combinatorially"]+=1
        continue
    cond2=cond+balance(U)+["(>= "+n+" 0)" for n in U]
    cond2+=["(>= (- "+x+" "+y+") "+str(z)+")" for x,y,z in zip(H,U,d)]
    eventual=join("or",[join("and",["(or (>= "+H[i]+" "+str(d[i]+g[i])+
                                     ") (> "+U[i]+" 0))" for i in np.flatnonzero(g)])
                        for g in hard])
    pair=solve(H+U,cond2+[eventual])
    if pair is None:
        stats["no delayed cut by integer UNSAT"]+=1
    else:
        hh,u=pair[:30],pair[30:]; s=hh-u
        ts=[]
        for g in gs:
            q=d+g-s
            if np.any((q>0)&(u==0)): continue
            ts.append(max([0]+[(int(q[i])+int(u[i])-1)//int(u[i])
                                for i in np.flatnonzero(q>0)]))
        A=min(ts); assert A>=2
        delays.append((oi,A,integrate(s),integrate(u)))
print("All 87 shape orbits:",dict(stats))
print("Orbits admitting doubled count five, with explicit seeds:",linear)
print("Orbits admitting delayed finite thresholds, with (orbit,A,seed,direction):",delays)
print("Largest minimal neighbor deficit above the three-point minimum:",limit,
      "elapsed",round(time.monotonic()-start,2))
```
