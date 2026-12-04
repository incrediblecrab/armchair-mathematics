```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
import ctypes as C, ctypes.util, time
import numpy as np

start=time.monotonic()
def lr(a,b,c,cap=10,rows=False):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return [] if rows else 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); n=0; out=[]
    def visit(k):
        nonlocal n
        if k==len(cells):
            n+=1
            if rows: out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
            return
        i,j=cells[k]; lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; grid[i][j]=t+1
            visit(k+1); used[t]-=1
            if n==cap: return
    visit(0)
    return out if rows else n

H=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    L={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for it,i in enumerate(S):
        for j in S[it:]:
            for k in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[k],2)!=1: continue
                l=tuple(9-x for x in k[::-1])
                H.append(L[i]+L[j]+L[l])
                if i!=j: H.append(L[j]+L[i]+L[l])
H=np.array(H,dtype=np.int32)
assert H.shape==(8499,21)
B=[tuple(Counter((m>>j).bit_count() for j in range(8)).values()) for m in range(128)]
cost=[sum(z*(z-1)//2 for z in b) for b in B]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

isl=C.CDLL(ctypes.util.find_library("isl"))
ptr=C.c_void_p
def fn(n,rest,*args):
    f=getattr(isl,"isl_"+n); f.argtypes=list(args); f.restype=rest; return f
ctx=fn("ctx_alloc",ptr)()
rd=fn("set_read_from_str",ptr,ptr,C.c_char_p)
mr=fn("map_read_from_str",ptr,ptr,C.c_char_p)
simplify=fn("set_remove_redundancies",ptr,ptr)
copy=fn("set_copy",ptr,ptr)
minus=fn("set_subtract",ptr,ptr,ptr)
apply=fn("set_apply",ptr,ptr,ptr)
inter=fn("set_intersect",ptr,ptr,ptr)
empty=fn("set_is_empty",C.c_int,ptr)
bounded=fn("set_is_bounded",C.c_int,ptr)
coalesce=fn("set_coalesce",ptr,ptr)
countval=fn("set_count_val",ptr,ptr)
num=fn("val_get_num_si",C.c_long,ptr)
coord=fn("point_get_coordinate_val",ptr,ptr,C.c_int,C.c_uint)
freev=fn("val_free",ptr,ptr); frees=fn("set_free",ptr,ptr); freep=fn("point_free",ptr,ptr)
callback=C.CFUNCTYPE(C.c_int,ptr,ptr)
each=fn("set_foreach_point",C.c_int,ptr,callback,ptr)
def read(s):
    v=rd(ctx,s.encode()); assert v,s
    return v
def linear(row,names):
    return " ".join(f"{int(a):+d}*{v}" for a,v in zip(row,names) if a).lstrip("+") or "0"

def triple(cols,x):
    xx=[0]*21
    for j,k in zip(cols,x): xx[j]=int(k)
    W=[tuple(sum(xx[7*i+j:7*i+7]) for j in range(8)) for i in range(3)]
    d,r=divmod(sum(map(sum,W)),8)
    a,c,b=sorted(W,key=sum,reverse=True)
    nu=tuple(d-u for u in c[::-1])
    assert not r and nu[-1]>=0
    return a,b,nu

# On the face where every gap outside J equals t, all possible degree-zero
# residuals vanish outside J. Subtract the translates by short CLOSED
# residuals using exact Presburger set difference. If the remainder is
# bounded, exhaust it. Testing smaller remainder points against the full
# closed cone removes any spurious minima even if a long residual was
# absent from the initial translation list.
def basis_face(cols,J,base,weight0):
    idx=cols[list(J)]
    d=len(idx); names=[f"x{i}" for i in range(d)]
    var="["+",".join(names)+"]"
    F=H[:,idx]
    g=np.gcd.reduce(abs(F),axis=1)
    if np.any((g==0)&(base<8)): return [],0
    ok=g!=0
    A,inv=np.unique(F[ok]//g[ok,None],axis=0,return_inverse=True)
    rhs=np.full(len(A),-10000,dtype=np.int32)
    np.maximum.at(rhs,inv.ravel(),-((base[ok]-8)//g[ok]))
    w=idx%7+1
    cond=[f"{v}>=0" for v in names]
    cond+=[f"exists q : 8*q = {weight0} + ({linear(w,names)})"]
    cond+=[f"({linear(row,names)}) >= {b}" for row,b in zip(A,rhs)]
    S=simplify(read("{"+var+" : "+" and ".join("("+c+")" for c in cond)+"}"))
    assert S
    if empty(S):
        frees(S); return [],0
    T=copy(S); seeds=[]; controls=0
    for radius in (1,2,4,8):
        if bounded(T): break
        if (radius+1)**d>200000: break
        X=np.array(list(product(range(radius+1),repeat=d)),dtype=np.int32)
        X=X[((X@w)%8==0)&(X.max(axis=1)>(radius//2 if radius>1 else 0))]
        if not len(X): continue
        X=X[np.argsort(X.sum(axis=1),kind="stable")]
        for batch in np.array_split(X,max(1,(len(X)+511)//512)):
            V=batch@A.T
            for z,sl in zip(batch,V):
                if sl.min()<0: continue
                if any(np.all(u<=z) and np.all(h<=sl) for u,h in seeds): continue
                seeds.append((z.copy(),sl.copy()))
                target="["+",".join(f"{v}+{int(k)}" for v,k in zip(names,z))+"]"
                M=mr(ctx,("{"+var+" -> "+target+"}").encode())
                assert M
                T=minus(T,apply(copy(S),M)); controls+=1
                assert T
        if controls>2: T=coalesce(T)
    if not bounded(T):
        frees(T); frees(S); return None,controls
    val=countval(T); n=num(val); freev(val)
    if n<0 or n>100000:
        frees(T); frees(S); return None,controls
    points=[]
    @callback
    def collect(pt,_):
        z=[]
        for j in range(d):
            v=coord(pt,3,j); z.append(num(v)); freev(v)
        points.append(tuple(z)); freep(pt); return 0
    assert each(T,collect,None)==0
    assert len(points)==n
    frees(T); frees(S)
    mins=[]
    for z in sorted(points,key=lambda t:(sum(t),t)):
        x=np.array(z,dtype=np.int32); sl=A@x
        if any(np.all(y<=x) and np.all(v<=sl) for y,v in mins): continue
        mins.append((x,sl))
    return [x for x,v in mins],controls

pilots=[(69,77,91),(35,78,107),(71,77,79),(13,31,124)]
for p in pilots:
    assert p in pats
    cols=np.array([7*k+j for k,m in enumerate(p) for j in range(7) if m>>j&1])
    w=cols%7+1; base=H[:,cols].sum(axis=1); d=len(cols)
    seen=set(); hist=Counter(); unresolved=Counter(); complete=Counter()
    best=None; low=[]
    for k in range(1,5):
        for J in combinations(range(d),k):
            if time.monotonic()-start>232: break
            pts,nres=basis_face(cols,J,base,int(w.sum()))
            if pts is None:
                unresolved[k]+=1; continue
            complete[k]+=1
            for z in pts:
                x=np.ones(d,dtype=np.int32); x[list(J)]+=z
                key=tuple(map(int,x))
                if key in seen: continue
                seen.add(key)
                assert np.all(H[:,cols]@x>=8) and int(w@x)%8==0
                tr=triple(cols,x); n=lr(*tr)
                hist[n]+=1
                if best is None or sum(key)>sum(best[0]): best=(key,tr,n)
                if n<4: low.append((key,tr,n))
        if time.monotonic()-start>232: break
    print("orbit",p,"unbounded excess support faces completed",sorted(complete.items()),
          "unresolved",sorted(unresolved.items()),"distinct actual degree-one generators",
          len(seen),"coefficients (10 means >=10)",dict(hist),"below four",low[:5],flush=True)
    if best:
        x,tr,n=best
        print("largest excess",sum(x)-d,"gaps",x,"triple",tr,"capped coefficient",n,
              "four tableaux",lr(*tr,4,True),flush=True)
    if time.monotonic()-start>232: break
print("elapsed",round(time.monotonic()-start,1))
```
