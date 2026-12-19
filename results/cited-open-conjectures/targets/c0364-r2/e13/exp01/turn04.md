```python
from itertools import combinations
from functools import cache
from collections import defaultdict, Counter
import ctypes as ct
from ctypes.util import find_library
import numpy as np
import time

# Self-contained: the runner does not retain files from earlier turns.
start = time.monotonic()
E = [(r,i) for r in range(3) for i in range(r,8) if (r,i)!=(1,7)]
n = len(E)+7
names = ["z%d"%j for j in range(n)]
U = np.eye(n,dtype=int)
O = U[0]*0
def add(seq):
    return sum(seq,O)
X = [[U[E.index((r,i))] if (r,i) in E else O for i in range(8)] for r in range(3)]
D = U[len(E):]
R = [add(row) for row in X]
W = [add(X[r][i] for r in range(3)) for i in range(8)]
Q = R[1]
P = R[0]-Q
L = [add(D[i:]) for i in range(8)]
V = [l+w for l,w in zip(L,W)]
def boundary(t):
    return tuple(int(a@t) for a in L),int(P@t),int(Q@t),tuple(int(a@t) for a in V)
def tableaux(bd):
    l,p,q,v = bd
    w = [y-x for x,y in zip(l,v)]
    sh = (p+q,q,q)
    def visit(i,left,prev,path):
        if i==8:
            if left==(0,0,0):
                yield np.array([path[j][r] for r,j in E]+[a-b for a,b in zip(l,l[1:])],dtype=int)
            return
        for c in range(max(0,w[i]-left[0]-left[1]),min(left[2],w[i],left[2]-left[1])+1):
            for b in range(max(0,w[i]-c-left[0]),min(left[1],w[i]-c,p+left[1]-left[0])+1):
                u=(w[i]-b-c,b,c)
                if i and any(l[i-1]-l[i]+sum(prev[:r])<sum(u[:r+1]) for r in range(3)):
                    continue
                yield from visit(i+1,tuple(a-b for a,b in zip(left,u)),u,path+(u,))
    yield from visit(0,sh,None,())
def key(t):
    row=[[i+1 for i in range(8) for _ in range(int(X[r][i]@t))] for r in range(3)]
    cc=list(zip(*row))
    assert all(a<b<c for a,b,c in cc)
    return tuple(sorted(Counter(cc).items())),tuple(row[0][len(cc):])

A={}
def ge(a,b):
    if np.any(a):
        k=tuple(a)
        A[k]=max(A.get(k,b),b)
    else:
        assert b<=0
for j in range(len(E)): ge(U[j],0)
for i in range(7):
    ge(D[i],1)
    ge(V[i]-V[i+1],1)
ge(P,1)
ge(Q,2)
for r in range(2):
    for i in range(8):
        ge(add(X[r][:i])-add(X[r+1][:i+1]),0)
for i in range(7):
    for r in range(3):
        ge(D[i]+add(X[s][i] for s in range(r))-add(X[s][i+1] for s in range(r+1)),0)
AM=np.array(list(A),dtype=int)
rhs=np.array(list(A.values()),dtype=int)
control=((25,23,21,20,11,10,1,0),2,16,(28,26,25,23,21,19,10,9))
bds=[control,((27,16,13,9,6,3,2,0),1,14,(29,28,16,14,13,10,6,3)),
     ((13,12,9,7,5,3,2,0),2,10,(23,14,12,10,9,7,5,3))]
for bd in bds:
    T=list(tableaux(bd))
    assert all(boundary(t)==bd and min(AM@t-rhs)>=0 for t in T)
    keys=[key(t) for t in T]
    assert len({k for k,s in keys})==len(T)
    if bd==control:
        assert len(T)==61
        print("control:",len(T),sorted(Counter(s for k,s in keys).items()),flush=True)
    else:
        print("residual",bd,"exact coefficient",len(T),"4 distinct witnesses:",keys[:4],flush=True)

@cache
def rigid(a,b,c):
    if any(max(x,y)>z for x,y,z in zip(a,b,c)): return False
    r=len(a)
    cells=[(i,j) for i in range(r) for j in range(c[i]-1,a[i]-1,-1)]
    used,grid=[0]*r,{}
    def rec(t):
        if t==len(cells): return 1
        i,j=cells[t]
        cnt=0
        for k in range(grid.get((i-1,j),-1)+1,grid.get((i,j+1),r-1)+1):
            if used[k]==b[k] or (k and used[k]==used[k-1]): continue
            used[k]+=1
            grid[i,j]=k
            cnt+=rec(t+1)
            del grid[i,j]
            used[k]-=1
            if cnt>=2: break
        return cnt
    return rec(0)==1
F=[]
total=0
for r in range(1,8):
    S=list(combinations(range(8),r))
    part={I:tuple(i-j for j,i in reversed(list(enumerate(I)))) for I in S}
    groups=defaultdict(list)
    for I in S: groups[sum(part[I])].append(I)
    forms=set()
    for I in S:
        for J in S:
            for K in groups[sum(part[I])+sum(part[J])]:
                if rigid(part[I],part[J],part[K]):
                    total+=1
                    forms.add(tuple(-i for i in I)+K+(int(0 in J),sum(j<3 for j in J)))
    arr=np.array(sorted(forms),dtype=int)
    for h in arr:
        if np.count_nonzero(np.all(arr<=h,axis=1))==1:
            F.append((tuple(-h[:r]),tuple(h[r:2*r]),h[-2],h[-1]))
assert (total,len(F))==(8499,1161)
HM=np.array([add(L[i] for i in I)-add(V[k] for k in K)+a*P+b*Q for I,K,a,b in F])
def lin(a):
    s=[v if k==1 else ("(- %s)"%v if k==-1 else "(* %d %s)"%(k,v)) for k,v in zip(a,names) if k]
    return "0" if not s else s[0] if len(s)==1 else "(+ "+" ".join(s)+")"
def pred(delta):
    a=AM@delta
    return "(and "+" ".join("(>= s%d %d)"%(i,-a[i]) for i in np.flatnonzero(a<0))+")"
B=["(declare-const %s Int)"%v for v in names]
for j,(a,b) in enumerate(zip(AM,rhs)):
    B+=["(define-fun s%d () Int (- %s %d))"%(j,lin(a),b),"(assert (>= s%d 0))"%j]
B.append("(assert (= %s 0))"%lin(R[1]-R[2]))
rect=[]
for r,s in combinations(range(3),2):
    for i,j in combinations(range(8),2):
        if all(e in E for e in [(r,i),(r,j),(s,i),(s,j)]):
            rect.append(X[r][i]-X[r][j]-X[s][i]+X[s][j])
assert all(next(z for z in m if z)>0 for m in rect)
B.extend("(assert (not %s))"%pred(-m) for m in rect)
B.append("(assert ((_ at-most 2) "+" ".join(pred(m) for m in rect)+"))")
Z=ct.CDLL(find_library("z3"))
ptr=ct.c_void_p
strp=ct.c_char_p
def api(n,ret,*args):
    f=getattr(Z,"Z3_"+n)
    f.restype=ret
    f.argtypes=args
    return f
cfg=api("mk_config",ptr)
param=api("set_param_value",None,ptr,strp,strp)
context=api("mk_context",ptr,ptr)
delcfg=api("del_config",None,ptr)
delctx=api("del_context",None,ptr)
solver=api("mk_solver",ptr,ptr)
incs=api("solver_inc_ref",None,ptr,ptr)
parse=api("solver_from_string",None,ptr,ptr,strp)
check=api("solver_check",ct.c_int,ptr,ptr)
why=api("solver_get_reason_unknown",strp,ptr,ptr)
model=api("solver_get_model",ptr,ptr,ptr)
incm=api("model_inc_ref",None,ptr,ptr)
sortint=api("mk_int_sort",ptr,ptr)
sym=api("mk_string_symbol",ptr,ptr,strp)
const=api("mk_const",ptr,ptr,ptr,ptr)
evalm=api("model_eval",ct.c_bool,ptr,ptr,ptr,ct.c_bool,ct.POINTER(ptr))
number=api("get_numeral_string",strp,ptr,ptr)
def solve(script,ms):
    c=cfg()
    param(c,b"timeout",str(ms).encode())
    ctx=context(c)
    delcfg(c)
    try:
        s=solver(ctx)
        incs(ctx,s)
        parse(ctx,s,"\n".join(script).encode())
        res=check(ctx,s)
        if res==-1: return "unsat",None
        if res==0: return why(ctx,s).decode(),None
        m=model(ctx,s)
        incm(ctx,m)
        sort=sortint(ctx)
        val=[]
        for n in names:
            out=ptr()
            assert evalm(ctx,m,const(ctx,sym(ctx,n.encode()),sort),True,ct.byref(out))
            val.append(int(number(ctx,out)))
        return "sat",np.array(val,dtype=int)
    finally:
        delctx(ctx)
ids={i for i,h in enumerate(F) if len(h[0]) in (1,7)}
learned=[]
print("coordinates, slacks, signed rectangle moves",n,len(AM),2*len(rect),flush=True)
for it in range(40):
    if time.monotonic()-start>235: break
    st,t=solve(B+["(assert (>= %s 2))"%lin(HM[i]) for i in sorted(ids)]+learned,22000)
    print("iteration",it,"Horn rows",len(ids),"learned blocks",len(learned),st,flush=True)
    if t is None: break
    bd=boundary(t)
    h=HM@t
    bad=np.flatnonzero(h<2)
    if len(bad):
        pick=sorted(bad,key=lambda i:(h[i],sum(abs(HM[i])),int(i)))[:24]
        ids.update(map(int,pick))
        print("violations, minimum, added",len(bad),int(min(h)),list(map(int,pick)),flush=True)
        continue
    alternatives=[]
    dec=None
    for u in tableaux(bd):
        if np.array_equal(u,t): continue
        if tuple(u)<tuple(t):
            dec=u-t
            break
        alternatives.append(u-t)
        if len(alternatives)==3: break
    print("Horn-feasible boundary",bd,"minimum",int(min(h)),flush=True)
    if dec is not None:
        learned+=["(assert (not %s))"%pred(dec)]
    elif len(alternatives)==3:
        learned+=["(assert (not (and "+" ".join(pred(m) for m in alternatives)+")))"]
    else:
        print("at most 3 on superset; residual and stretching not yet tested",
              [key(u) for u in tableaux(bd)],flush=True)
        break
print("final Horn indices",sorted(ids),"elapsed",round(time.monotonic()-start,1),flush=True)
```
