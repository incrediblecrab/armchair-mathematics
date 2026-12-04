```python
from itertools import combinations, product
from collections import Counter
import ctypes as C, ctypes.util, re, time, math
import numpy as np

start=time.monotonic()
def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return []
    boxes=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); out=[]
    def visit(k):
        if k==len(boxes):
            out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a))); return
        i,j=boxes[k]
        lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            grid[i][j]=t+1; used[t]+=1
            visit(k+1); used[t]-=1
            if len(out)==cap: return
    visit(0); return out

H=[]; masks=[]; ranks=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    N={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    ms={i:sum(1<<(j-1) for j in i) for i in S}
    by={}
    for i in S: by.setdefault(sum(P[i]),[]).append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by.get(sum(P[i])+sum(P[j]),()):
                if len(lr(P[i],P[j],P[k],2))!=1: continue
                l=tuple(9-x for x in k[::-1])
                for a,b in ([(i,j)] if i==j else [(i,j),(j,i)]):
                    H.append(N[a]+N[b]+N[l]); masks.append((ms[a],ms[b],ms[l])); ranks.append(r)
H=np.array(H,dtype=np.int32); ranks=np.array(ranks); masks=np.array(masks)
assert H.shape==(8499,21)
def lib(name): return C.CDLL(ctypes.util.find_library(name))
ptr=C.c_void_p
def fn(lib,n,restype,*args):
    f=getattr(lib,n); f.restype=restype; f.argtypes=list(args); return f
isl=lib("isl")
ic=fn(isl,"isl_ctx_alloc",ptr)()
read=fn(isl,"isl_basic_set_read_from_str",ptr,ptr,C.c_char_p)
remove=fn(isl,"isl_basic_set_remove_redundancies",ptr,ptr)
getlist=fn(isl,"isl_basic_set_get_constraint_list",ptr,ptr)
ncon=fn(isl,"isl_constraint_list_n_constraint",C.c_int,ptr)
get=fn(isl,"isl_constraint_list_get_constraint",ptr,ptr,C.c_int)
coef=fn(isl,"isl_constraint_get_coefficient_val",ptr,ptr,C.c_int,C.c_int)
num=fn(isl,"isl_val_get_num_si",C.c_long,ptr)
eqp=fn(isl,"isl_constraint_is_equality",C.c_int,ptr)
free={k:fn(isl,"isl_"+k+"_free",ptr,ptr) for k in ("basic_set","constraint","constraint_list","val")}
zl=lib("z3")
mkconf=fn(zl,"Z3_mk_config",ptr); delconf=fn(zl,"Z3_del_config",None,ptr)
mkctx=fn(zl,"Z3_mk_context",ptr,ptr); delctx=fn(zl,"Z3_del_context",None,ptr)
ev=fn(zl,"Z3_eval_smtlib2_string",C.c_char_p,ptr,C.c_char_p)
def packed(z): return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")

def facets(p):
    cols=np.array([7*k+j for k,m in enumerate(p) for j in range(7) if m>>j&1])
    d=len(cols); F=H[:,cols]
    if np.any(~F.any(axis=1)): return cols,None
    keep=[]
    for r in range(1,8):
        ix=np.flatnonzero(ranks==r); dic=[]
        for k,m in enumerate(p):
            V=F[ix][:,cols//7==k]
            dic.append({z:(packed((V<=V[j]).all(axis=1)),packed((V==V[j]).all(axis=1)))
                        for z,j in zip(*np.unique(masks[ix,k],return_index=True))})
        for j,(a,b,c) in enumerate(masks[ix].tolist()):
            A,E=dic[0][a]; B,G=dic[1][b]; D,J=dic[2][c]
            eq=E&G&J
            if A&B&D==eq and (eq&-eq).bit_length()==j+1: keep.append(ix[j])
    U=np.concatenate((F[keep],np.eye(d,dtype=int)))
    U=np.unique(U//np.gcd.reduce(abs(U),axis=1)[:,None],axis=0)
    names=[f"x{i}" for i in range(d)]
    def form(row): return " ".join(f"{z:+}*{v}" for z,v in zip(row,names) if z).lstrip("+")
    text="{ ["+",".join(names)+"] : "+" and ".join(form(row)+">=0" for row in U)+" }"
    bs=remove(read(ic,text.encode())); assert bs
    L=getlist(bs); R=[]; affine=False
    for j in range(ncon(L)):
        c=get(L,j); rr=[]
        for i in range(d):
            v=coef(c,3,i); rr.append(num(v)); free["val"](v)
        affine |= bool(eqp(c)); R.append(rr); free["constraint"](c)
    free["constraint_list"](L); free["basic_set"](bs)
    return cols,None if affine else np.array(R,dtype=np.int64)

def triple(cols,x):
    a=np.zeros(21,dtype=int); a[cols]=x
    W=[tuple(map(int,[sum(row[j:]) for j in range(8)])) for row in a.reshape(3,7)]
    shift,rem=divmod(sum(map(sum,W)),8)
    if rem: return None
    a,c,b=sorted(W,key=sum,reverse=True)
    nu=tuple(shift-v for v in c[::-1])
    if nu[-1]<0: return None
    return a,b,nu

def smtlin(row,names):
    terms=[v if z==1 else f"(* {int(z)} {v})" for z,v in zip(row,names) if z]
    return "(+ "+" ".join(terms)+")" if len(terms)>1 else terms[0] if terms else "0"

def test(p):
    cols,R=facets(p)
    if R is None:
        print(p,"strict infeasible",flush=True); return
    w=(cols%7+1).tolist(); d=len(w)
    h=np.array([math.gcd(*(8*int(v) for v in row),
                         *(int(row[i])*w[j]-int(row[j])*w[i] for i,j in combinations(range(d),2)))//math.gcd(8,*w)
                for row in R])
    cfg=mkconf(); ctx=mkctx(cfg); delconf(cfg)
    def smt(s): return ev(ctx,s.encode()).decode().strip()
    names=[f"x{i}" for i in range(d)]
    setup=["(set-option :timeout 12000)","(set-logic QF_LIA)"]+[
           f"(declare-const {v} Int)" for v in names+["q"]]
    setup.append(f"(assert (= {smtlin(w,names)} (* 8 q)))")
    for j,(row,step) in enumerate(zip(R,h)):
        setup += [f"(define-fun f{j} () Int {smtlin(row,names)})",f"(assert (>= f{j} {step}))"]
    assert not smt("\n".join(setup))
    def blocker(sl):
        terms=[f"(< f{i} {int(sl[i])})" for i in np.flatnonzero(sl>h)]
        return "(assert "+("(or "+" ".join(terms)+")" if terms else "false")+")"
    X=np.array(list(product(range(2),repeat=d)),dtype=np.int16)
    X=X[(X@w)%8==0]
    V=X@R.T
    ok=(V>=0).all(axis=1); X=X[ok]; V=V[ok]
    keep=[]
    for x,sl in zip(X,V):
        tr=triple(cols,x)
        if tr and len(lr(*tr))==4:
            keep.append((sum(sl>h),sum(x),tuple(x),np.maximum(sl,h)))
    keep.sort(key=lambda t:(t[0],t[1],t[2]))
    minimal=[]; seeds=[]
    for _,__,x,sl in keep:
        if any(np.all(t<=sl) for t in minimal): continue
        minimal.append(sl); seeds.append(x)
    cmds="\n".join(map(blocker,minimal))
    if cmds: assert not smt(cmds)
    print("orbit",p,"facets",len(R),"four binary seeds",len(keep),"incomparable blockers",len(minimal),
          "shortest blocker",min((np.count_nonzero(sl>h) for sl in minimal),default=None),flush=True)
    for iteration in range(6):
        result=smt("(check-sat)")
        if result!="sat":
            print("  unbounded search:",result,"after",iteration,"additional strict seeds",flush=True); break
        model=smt("(get-value ("+" ".join(names)+"))")
        x=np.array([int(z) for z in re.findall(r"\(x\d+ (\d+)\)",model)])
        assert len(x)==d
        upper=R@x
        assert np.all(upper>=h) and all(np.any(upper<t) for t in minimal)
        # Descend in the ACTUAL closed LR-cone order, not componentwise order.
        # All smaller strict boundaries remain outside all preceding translates.
        assert not smt("(push)\n"+"\n".join(f"(assert (<= f{i} {u}))" for i,u in enumerate(upper)))
        tot=smtlin([1]*d,names)
        least=d; high=int(sum(x))
        certified=True
        while least<high:
            mid=(least+high)//2
            assert not smt(f"(push)\n(assert (<= {tot} {mid}))")
            res=smt("(check-sat)")
            if res=="sat":
                x=np.array([int(z) for z in re.findall(r"\(x\d+ (\d+)\)",smt("(get-value ("+" ".join(names)+"))"))])
                high=int(sum(x))
            elif res=="unsat": least=mid+1
            else: certified=False
            assert not smt("(pop)")
            if not certified: break
        assert not smt("(pop)")
        tr=triple(cols,x); tabs=lr(*tr)
        print("  strict",("degree-one generator" if certified else "boundary"),"excess",sum(x)-d,
              "gaps",x.tolist(),"triple",tr,"capped count",len(tabs),flush=True)
        if len(tabs)<4:
            print("  below four",tabs,flush=True); break
        assert not smt(blocker(R@x))
    delctx(ctx)

for p in [(71,77,79),(69,77,91),(35,78,107),(13,31,124)]:
    if time.monotonic()-start>210: break
    test(p)
print("elapsed",round(time.monotonic()-start,1))
```
