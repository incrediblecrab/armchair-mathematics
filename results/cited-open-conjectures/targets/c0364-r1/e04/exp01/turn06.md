```python
from itertools import combinations, product, permutations
from collections import Counter
import ctypes as C
from ctypes.util import find_library
import math, re, time
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

start=time.monotonic()
def lr(a,b,v,cap=4,words=False):
    if sum(a)+sum(b)!=sum(v) or any(x>y for x,y in zip(a,v)):
        return [] if words else 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={c:k for k,c in enumerate(cells)}
    nb=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    u,w,out=[0]*len(b),[0]*len(cells),[]
    cnt=0
    def visit(k):
        nonlocal cnt
        if k==len(w):
            cnt+=1
            if words: out.append(tuple(x+1 for x in w))
            return
        t,r,i=nb[k]
        for x in range(w[t]+1 if t>=0 else 0,
                       1+min(i,len(b)-1,w[r] if r>=0 else len(b)-1)):
            if u[x]==b[x] or (x and u[x]==u[x-1]): continue
            u[x]+=1
            w[k]=x
            visit(k+1)
            u[x]-=1
            if cap is not None and cnt>=cap: return
    visit(0)
    return out if words else cnt

def horn():
    z=set()
    for r in range(1,7):
        S=list(combinations(range(7),r))
        p={I:tuple(x-j for j,x in reversed(list(enumerate(I)))) for I in S}
        b={I:tuple(7*sum(i<t for i in I)-r*t for t in range(1,7)) for I in S}
        by={}
        for K in S: by.setdefault(sum(p[K]),[]).append(K)
        for I,J in product(S,repeat=2):
            for K in by.get(sum(p[I])+sum(p[J]),[]):
                if lr(p[I],p[J],p[K],2)==1:
                    z.add(b[I]+b[J]+b[tuple(6-i for i in K[::-1])])
    return np.array(sorted(z),dtype=np.int32)

def fun(lib,name,ret,args):
    f=getattr(lib,name)
    f.argtypes=args
    f.restype=ret
    return f
P,I,S=C.c_void_p,C.c_int,C.c_char_p
isl=C.CDLL(find_library("isl"))
ctx=fun(isl,"isl_ctx_alloc",P,[])()
basic=fun(isl,"isl_basic_set_read_from_str",P,[P,S])
red=fun(isl,"isl_basic_set_remove_redundancies",P,[P])
matrix=fun(isl,"isl_basic_set_inequalities_matrix",P,[P,I,I,I,I,I])
nrows=fun(isl,"isl_mat_rows",I,[P])
ncols=fun(isl,"isl_mat_cols",I,[P])
val=fun(isl,"isl_mat_get_element_val",P,[P,I,I])
si=fun(isl,"isl_val_get_num_si",C.c_long,[P])
vf=fun(isl,"isl_val_free",P,[P])
mf=fun(isl,"isl_mat_free",P,[P])
bf=fun(isl,"isl_basic_set_free",P,[P])

def lin(row):
    return "".join(("+" if c>0 else "-")+str(abs(int(c)))+"*x"+str(i)
                   for i,c in enumerate(row) if c).lstrip("+") or "0"
def extreme(H):
    n=H.shape[1]
    R=np.r_[H,np.eye(n,dtype=np.int32)]
    R=np.unique(R//np.gcd.reduce(np.abs(R),axis=1)[:,None],axis=0)
    ss="{ ["+",".join("x"+str(i) for i in range(n))+"] : "+" and ".join(lin(r)+">=0" for r in R)+" }"
    b=basic(ctx,ss.encode())
    assert b
    b=red(b)
    assert b
    M=matrix(b,0,1,3,4,2)
    assert M and ncols(M)==n+1
    rows=[]
    for i in range(nrows(M)):
        t=[]
        for j in range(n+1):
            v=val(M,i,j)
            t.append(si(v))
            vf(v)
        assert t[0]==0
        rows.append(t[1:])
    mf(M); bf(b)
    A=np.array(rows,dtype=np.int32)
    assert set(map(tuple,A))<=set(map(tuple,R))
    return A

z3=C.CDLL(find_library("z3"))
conf=fun(z3,"Z3_mk_config",P,[])
mkctx=fun(z3,"Z3_mk_context",P,[P])
ev=fun(z3,"Z3_eval_smtlib2_string",S,[P,S])
delc=fun(z3,"Z3_del_config",None,[P])
delctx=fun(z3,"Z3_del_context",None,[P])
def smtlin(row):
    ts=[f"(* {int(c) if c>=0 else '(- '+str(-int(c))+')'} x{i})" for i,c in enumerate(row) if c]
    return ts[0] if len(ts)==1 else "(+ "+" ".join(ts)+")"
def part(g): return tuple(sum(g[i:]) for i in range(7))
ALL=horn()
print("original Horn rows",len(ALL),flush=True)

def experiment(pattern,budget=65):
    begun=time.monotonic()
    ix=np.flatnonzero(pattern)
    n=len(ix)
    H=ALL[:,ix]
    assert np.all(np.any(H!=0,axis=1))
    A=extreme(H)
    wt=np.tile(np.arange(1,7),3)[ix]
    # q_j is the exact step of this primitive linear form on the trace lattice.
    q=np.array([7 if any(np.all((r-i*wt)%7==0) for i in range(1,7)) else 1 for r in A])
    def boundary(x):
        g=np.zeros(18,dtype=np.int32)
        g[ix]=x
        a,b,c=(part(tuple(map(int,u))) for u in g.reshape(3,6))
        D,rem=divmod(sum(a)+sum(b)+sum(c),7)
        assert not rem
        return a,b,tuple(D-i for i in c[::-1])
    print("support",tuple(map(int,pattern)),"active gaps",n,"irredundant cone inequalities",len(A),
          "reduction seconds",round(time.monotonic()-begun,2),flush=True)
    # Catalog all feasible binary subboundaries on this face; retain the
    # minimal ones having four tableaux. Keep the others for shrinking models.
    X=np.array(list(product((0,1),repeat=n)),dtype=np.int16)
    X=X[(X@wt)%7==0]
    Y=(X@A.T)
    ok=np.all(Y>=0,axis=1)&(X.sum(axis=1)>0)
    X,Y=X[ok],Y[ok]
    assert np.all(Y%q==0)
    Y=Y//q
    oo=np.argsort(X.sum(axis=1),kind="stable")
    X,Y=X[oo],Y[oo]
    bank=[]
    def count(x,cap=4,words=False):
        a,b,v=boundary(x)
        return lr(b,a,v,cap,words)
    for x,y in zip(X,Y):
        if any(np.all(t<=y) for s,t in bank): continue
        if count(x)==4: bank.append((x.copy(),y.copy()))
    print("feasible nonzero binary vectors",len(X),"minimal binary four-hive seeds",len(bank),
          "cheapest blocking-list lengths",sorted(int(sum(y>1)) for x,y in bank)[:8],flush=True)

    cfg=conf(); z=mkctx(cfg); delc(cfg)
    def run(s): return ev(z,s.encode()).decode().strip()
    def emit(s):
        txt=run(s)
        if txt: raise RuntimeError(txt)
    emit("(set-option :timeout 6500)\n"+"\n".join(f"(declare-const x{i} Int)" for i in range(n))+
         "\n(declare-const tr Int)\n(assert (= "+smtlin(wt)+" (* 7 tr)))\n"+
         "\n".join(f"(define-fun h{j} () Int {smtlin(r)})\n(assert (>= h{j} {int(u)}))"
                   for j,(r,u) in enumerate(zip(A,q))))
    def cut(y):
        ds=[f"(< h{j} {int(v*q[j])})" for j,v in enumerate(y) if v>1]
        emit("(assert "+("(or "+" ".join(ds)+")" if ds else "false")+")")
    for x,y in bank: cut(y)
    # Normalize arm exchange / simultaneous dual only when it preserves this
    # support. All symmetry copies of every new seed are installed together.
    sym=[]
    for perm in permutations(range(3)):
        for rev in (False,True):
            o=np.arange(18).reshape(3,6)[list(perm)]
            if rev: o=o[:,::-1]
            o=o.ravel()
            if np.array_equal(pattern[o],pattern):
                sym.append(np.searchsorted(ix,o[ix]))
    for o in sym:
        if np.array_equal(o,np.arange(n)): continue
        # A representative can minimize this linear form over its symmetry orbit.
        rank=np.arange(1,n+1)
        dif=rank-rank[np.argsort(o)]
        emit("(assert (<= "+smtlin(dif)+" 0))")

    AA=np.vstack([np.column_stack([A,np.zeros(len(A),dtype=int)]),np.r_[wt,-7]])
    order=np.argsort(-X.sum(axis=1),kind="stable")
    X,Y=X[order],Y[order]
    outcome="time limit"; models=0; last=None; known={tuple(x) for x,y in bank}
    while time.monotonic()-begun<budget:
        status=run("(check-sat)")
        if status!="sat":
            outcome=status
            break
        txt=run("(get-value ("+" ".join(f"x{i}" for i in range(n))+"))")
        pairs=re.findall(r"\(x(\d+)\s+(\d+)\)",txt)
        assert len(pairs)==n,txt
        x=np.array([int(dict(pairs)[str(i)]) for i in range(n)],dtype=np.int64)
        y=A@x
        assert np.all(y>=q) and np.all(x>=1) and x@wt%7==0
        assert all(not np.all(t*q<=y) for s,t in bank)
        # Numerical optimization only proposes a smaller integral point. Its
        # membership, strictness and domination by the model are checked exactly.
        m=milp(np.r_[np.ones(n),0],integrality=np.ones(n+1),
               bounds=Bounds(np.zeros(n+1),np.full(n+1,np.inf)),
               constraints=LinearConstraint(AA,np.r_[q,0],np.r_[y,0]),
               options={"time_limit":1.0})
        if m.x is not None:
            v=np.rint(m.x[:n]).astype(np.int64)
            if np.all(v>=1) and v@wt%7==0 and np.all(A@v>=q) and np.all(A@v<=y):
                x=v
        assert np.all(H@x>=7)
        models+=1
        k=count(x)
        if k<4:
            print("SURVIVOR",boundary(x),"coefficient",k,"support",pattern,flush=True)
            if k==3:
                a,b,v=boundary(x)
                for M in range(2,17):
                    value=lr(tuple(M*i for i in b),tuple(M*i for i in a),tuple(M*i for i in v),None)
                    print("stretch",M,value,flush=True)
                    if value not in (2*M+1,(M+1)*(M+2)//2): break
            outcome="base below four"
            break
        # Reduce the seed even onto the boundary of this face without losing
        # any of its four tableaux. Each removed difference is feasible.
        y=(A@x)//q
        while True:
            chosen=False
            for j in np.flatnonzero(np.all(Y<=y,axis=1)):
                v=x-X[j]
                if count(v)==4:
                    x,y=v,y-Y[j]
                    chosen=True
                    break
            if not chosen: break
        if last is None:
            last=(boundary(x),count(x,4,True))
            print("first nonbinary seed + four words (skew nu/mu, content lambda):",last,flush=True)
        for o in sym:
            v=x[o]
            if tuple(v) not in known:
                known.add(tuple(v))
                sy=A@v
                assert np.all(sy>=0) and np.all(sy%q==0) and count(v)==4
                bank.append((v,sy//q))
                cut(sy//q)
        assert tuple(x) in known
        if models%20==0: print("models",models,"oriented seeds",len(bank),flush=True)
    print("unbounded exact solver:",outcome,"models refined",models,"oriented seeds",len(bank),
          "seconds",round(time.monotonic()-begun,2),flush=True)
    delctx(z)

for arm in [(0,0,1,0,1,0),(0,1,0,0,1,0),(0,1,0,1,0,0)]:
    if time.monotonic()-start>200: break
    experiment(np.array(arm+(1,)*12,dtype=np.int32))
```
