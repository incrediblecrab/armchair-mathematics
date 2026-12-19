```python
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["OMP_NUM_THREADS"]="1"
from itertools import permutations, combinations, islice
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import lcm
import ctypes as C
import numpy as np
from scipy.optimize import linprog
import time

start=time.monotonic()
seeds="-.1.11111 -.11.1111 -.111.111 1.1.1111 1.11.111 11.11.11 11.11.22211 11.111.22111 11.1111.21111 11.211.2211 11.2111.2111 111.111.21111 111.111.2211 111.211.2111 111.2211.32211 211.211.211 2211.2211.222 2211.2211.3111"
def arm(x): return tuple(map(int,x.replace("-","").ljust(6,"0")))
def dual(x): return tuple(x[0]-v for v in x[::-1])
A=sorted({p for b in seeds.split() for s in [tuple(map(arm,b.split(".")))]
          for t in (s,tuple(map(dual,s))) for p in permutations(t)})
idx={s:i for i,s in enumerate(A)}
G=[[idx[tuple(dual(s[j]) if d else s[j] for j in g)] for s in A]
   for d in (0,1) for g in permutations(range(3))]
def supports(k):
    return [s for s in combinations(range(len(A)),k)
            if all(s<=tuple(sorted(g[j] for j in s)) for g in G[1:])]
def boundary(s,m):
    x=[tuple(sum(a*b for a,b in zip(col,m)) for col in zip(*(A[i][j] for i in s))) for j in range(3)]
    t,rem=divmod(sum(map(sum,x)),6); assert not rem
    return x[0],x[1],tuple(t-a for a in x[2][::-1])
def tabs(p,q,r):
    n=len(p); used=[0]*n; rows=[]
    def visit(i):
        if i==n:
            if tuple(used)==q: yield tuple(rows)
            return
        prev=rows[-1] if rows else (0,)*n; w=r[i]-p[i]
        caps=[min(w,q[j]-used[j],used[j-1]-used[j] if j else w) for j in range(i+1)]
        tail=[0]*(i+2)
        for j in range(i,-1,-1): tail[j]=tail[j+1]+caps[j]
        row=[0]*n
        def put(j,left,b):
            if j==i+1:
                if left: return
                rows.append(tuple(row))
                for k,v in enumerate(row): used[k]+=v
                yield from visit(i+1)
                for k,v in enumerate(row): used[k]-=v
                rows.pop()
            else:
                for z in range(max(0,left-tail[j+1]),min(left,caps[j],b)+1):
                    row[j]=z
                    yield from put(j+1,left-z,b-z+prev[j])
        yield from put(0,w,p[i-1]-p[i] if i else w)
    if sum(p)+sum(q)==sum(r) and all(a<=b for a,b in zip(p,r)): yield from visit(0)

@lru_cache(None)
def geom(M):
    n=6*M; V={(i,j):h for h,(i,j) in enumerate((i,j) for i in range(2,n) for j in range(1,i))}
    R=[]
    for i in range(2,n+1):
        for j in range(1,i):
            R.extend([((i,j),(i-1,j-1),(i-1,j),(i,j-1)),
                      ((i-1,j-1),(i-1,j),(i-2,j-1),(i,j)),
                      ((i-1,j),(i,j),(i-1,j-1),(i,j+1))])
    B=np.zeros((len(R),len(V)),dtype=np.int64)
    for h,rh in enumerate(R):
        for k,v in enumerate(rh):
            if v in V: B[h,V[v]]+=1 if k<2 else -1
    return R,B
@lru_cache(None)
def slack(i,M):
    p,q,r=boundary((i,),(1,)); T=next(tabs(p,q,r)); H={}; n=6*M
    for u in range(n+1):
        for j in range(u+1):
            H[u,j]=sum(p[k//M]+sum(T[k//M][l//M] for l in range(k%M,j,M)) for k in range(u))
    assert all(H[n,j]==M*sum(p)+sum(q[k//M] for k in range(j)) for j in range(n+1))
    v=np.array([H[a]+H[b]-H[c]-H[d] for a,b,c,d in geom(M)[0]],dtype=np.int64)
    assert min(v)>=0
    return v

lib=C.CDLL("libisl.so.23"); ptr=C.c_void_p
cbtype=C.CFUNCTYPE(C.c_int,ptr,ptr)
def fn(name,rest,*args):
    f=getattr(lib,"isl_"+name); f.restype=rest; f.argtypes=list(args); return f
ctx=fn("ctx_alloc",ptr)()
fn("options_set_on_error",C.c_int,ptr,C.c_int)(ctx,1)
reset=fn("ctx_reset_error",None,ptr); read=fn("set_read_from_str",ptr,ptr,C.c_char_p)
bounded=fn("set_is_bounded",C.c_int,ptr); scan=fn("set_foreach_point",C.c_int,ptr,cbtype,ptr)
freepoint=fn("point_free",ptr,ptr); freeset=fn("set_free",ptr,ptr); errmsg=fn("ctx_last_error_msg",C.c_char_p,ptr)

def prepare(s,M):
    B=geom(M)[1].copy(); Z=np.stack([slack(i,M) for i in s],axis=1)
    tight=np.flatnonzero(~Z.any(axis=1)); T=B[tight]; k,d=T.shape
    # Seek a positive dependency among tight normals. The LP is only an
    # accelerator: no equality may be used without the integer identity.
    if k:
        res=linprog(np.r_[np.zeros(d),-np.ones(k)],A_ub=np.c_[-T,np.eye(k)],b_ub=np.zeros(k),
                    bounds=[(None,None)]*d+[(0,1)]*k,method="highs")
        assert res.success
        y=[Fraction(float(x)).limit_denominator(10000) for x in -res.ineqlin.marginals]
        den=lcm(*(x.denominator for x in y))
        y=[int(x*den) for x in y]
        assert min(y)>=0 and max(y)*k<2**60 and not (T.T@np.array(y,dtype=np.int64)).any()
        for h,a in zip(tight,y):
            if not a: continue
            v=B[h]
            piv=np.flatnonzero(abs(v)==1)
            if len(piv):
                j=piv[0]
                assert np.max(abs(B))<2**28
                B=np.delete(B-v[j]*B[:,j,None]*v,j,axis=1)
    d=B.shape[1]; text={}
    rows=[]
    for b,col in zip(B,Z):
        b=tuple(map(int,b))
        if not any(b): continue
        if b not in text:
            text[b]="".join(("+" if a>0 else "-")+(str(abs(a))+"*" if abs(a)!=1 else "")+"x"+str(i)
                            for i,a in enumerate(b) if a).lstrip("+")
        rows.append((text[b],tuple(map(int,col))))
    prefix="{ ["+",".join("x"+str(i) for i in range(d))+"]"
    cap=4 if M==1 else 7
    @lru_cache(None)
    def count(m):
        if not d: return 1
        bounds={}
        for f,col in rows:
            if any(a and b is None for a,b in zip(col,m)): continue
            val=sum(a*b for a,b in zip(col,m) if b is not None)
            if f not in bounds or val<bounds[f]: bounds[f]=val
        S=read(ctx,(prefix+(" : "+" and ".join(f+">="+str(-a) for f,a in bounds.items()) if bounds else "")+" }").encode())
        if not S: raise RuntimeError(errmsg(ctx))
        try:
            b=bounded(S)
            if b<0: raise RuntimeError(errmsg(ctx))
            if not b: return cap  # feasible origin plus integral recession direction
            z=0
            @cbtype
            def cb(pt,_):
                nonlocal z
                freepoint(pt); z+=1
                return -1 if z==cap else 0
            rc=scan(S,cb,None)
            if rc<0:
                if z!=cap: raise RuntimeError(errmsg(ctx))
                reset(ctx)
            return z
        finally: freeset(S)
    return count

def check(s,stats):
    k=len(s); one=(1,)*k
    # Four tableaux at the lower corner exclude the entire support.
    lo=len(list(islice(tabs(*boundary(s,one)),4)))
    if lo==4:
        stats["corner>=4"]+=1
        return
    unit=prepare(s,1); double=None
    assert unit(one)==lo
    stack=[(None,)*k]; seen=set(); cuts=set(); hist=Counter()
    while stack:
        u=stack.pop()
        if u in seen: continue
        seen.add(u)
        cut=next((m for m in sorted(cuts) if all(b is None or a<=b for a,b in zip(m,u))),None)
        if cut is None:
            c=unit(u)
            if c<=2:
                hist["unit<=2"]+=1
                continue
            if c==3:
                if double is None: double=prepare(s,2)
                v=double(u)
                if v>=7:
                    t=1
                    while True:
                        m=tuple(b if b is not None else t for b in u)
                        if unit(m)==3 and double(m)>=7: break
                        t*=2
                    p,q,r=boundary(s,m)
                    def tr(v): return tuple(sum(z>=a for z in v) for a in range(1,v[0]+1))
                    D=tuple(map(tr,(p,q,r))); n=max(map(len,D))
                    exact=[sum(1 for _ in tabs(*(tuple(M*x for x in a)+(0,)*(n-len(a)) for a in D))) for M in (1,2)]
                    assert exact[0]==3 and exact[1]>=7
                    print("COUNTEREXAMPLE",s,m,"conjugate triple",D,"exact counts",exact,flush=True)
                    raise SystemExit
                hist["unit=3,double="+str(v)]+=1
                continue
            m=list(u)
            for i,b in enumerate(u):
                def enough(x):
                    m[i]=x
                    return unit(tuple(m))>=4
                a=0; z=1
                while not enough(z):
                    a=z; z=min(2*z,b) if b is not None else 2*z
                    assert z>a
                while z-a>1:
                    h=(a+z)//2
                    if enough(h): z=h
                    else: a=h
                m[i]=z
            cut=tuple(m); cuts.add(cut)
            assert len(list(islice(tabs(*boundary(s,cut)),4)))==4
        for i,b in enumerate(cut):
            if b>1: stack.append(u[:i]+(b-1,)+u[i+1:])
    stats["frontier solved"]+=1; stats["finite four-cuts"]+=len(cuts); stats.update(hist)

# Horn masks are only for scheduling; no proper-equality or low-rank
# family is discarded by this computation.
def masks():
    H=[]
    for k in range(1,6):
        J=list(combinations(range(6),k))
        sh={I:tuple(v-j for j,v in reversed(list(enumerate(I)))) for I in J}
        for I in J:
            for K in J:
                for L in J:
                    if sum(sh[I])+sum(sh[K])==sum(sh[L]) and len(list(islice(tabs(sh[I],sh[K],sh[L]),2)))==1:
                        H.append((I,K,L))
    out=[]
    for i in range(len(A)):
        p,q,r=boundary((i,),(1,))
        out.append(sum(1<<j for j,(I,K,L) in enumerate(H)
                       if sum(p[a] for a in I)+sum(q[a] for a in K)==sum(r[a] for a in L)))
    return out
mask=masks(); S=supports(2); U=supports(3)
strict=[s for s in U if not mask[s[0]]&mask[s[1]]&mask[s[2]]]
other=[s for s in U if mask[s[0]]&mask[s[1]]&mask[s[2]]]
for label,seq in [("strict triples",strict),("all pairs",S),("remaining triples",other)]:
    stats=Counter()
    for j,s in enumerate(seq,1):
        check(s,stats)
        if j==len(seq) or j%500==0 or time.monotonic()-start>279:
            print(label,j,"of",len(seq),dict(stats),"seconds",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>279: raise SystemExit
```
