```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, time
import numpy as np

# Joint leading triple plateau on all three sides. Independently place
# one equal pair anywhere in the last five rows of each side; also allow
# a second disjoint pair on one side (total equal-block cost 12 or 13).
# No trailing unit tie is imposed. All positive gaps are unbounded.
start=time.monotonic()

@lru_cache(maxsize=50000)
def tabs(l,m,n,cap):
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n)) or
        any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    N=len(n); out=[]; path=[]
    def visit(i,used,prev):
        if i==N:
            out.append(tuple(path)); return
        w=n[i]-l[i]
        lim=[min(m[k]-used[k],used[k-1]-used[k] if k else w) for k in range(i+1)]
        suf=[0]*(i+2)
        for k in reversed(range(i+1)): suf[k]=suf[k+1]+lim[k]
        acc=[]; off=l[i-1]-l[i] if i else w
        def row(k,left):
            if k>i:
                if left: return
                new=tuple(used[j]+(acc[j] if j<=i else 0) for j in range(N))
                path.append("".join(str(j+1)*v for j,v in enumerate(acc)))
                visit(i+1,new,tuple(np.cumsum(acc).tolist()))
                path.pop(); return
            hi=lim[k]
            if i: hi=min(hi,off+(prev[k-1] if k else 0)-(w-left))
            for v in range(max(0,left-suf[k+1]),min(hi,left)+1):
                acc.append(v); row(k+1,left-v); acc.pop()
                if len(out)==cap: break
        if w<=suf[0]: row(0,w)
    visit(0,(0,)*N,())
    return tuple(out)

def horns(n):
    rows=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        shapes={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        by={}
        for s in S: by.setdefault(sum(shapes[s]),[]).append(s)
        indic={s:tuple(int(j in s) for j in range(n)) for s in S}
        for a,b in product(S,repeat=2):
            for c in by.get(sum(shapes[a])+sum(shapes[b]),()):
                if len(tabs(shapes[a],shapes[b],shapes[c],2))==1:
                    rows.append(indic[a]+indic[b]+tuple(-i for i in indic[c]))
    return np.array(rows,dtype=np.int32)
H8=horns(8); H5=horns(5)
assert len(H8)==8499

# A single generator search serves every support: since partition gaps
# are nonnegative, an additive decomposition cannot open a zero gap.
@lru_cache(None)
def parts(area,top,n):
    if not n: return ((),) if area==0 else ()
    return tuple((i,)+u for i in range((area+n-1)//n,min(top,area)+1)
                 for u in parts(area-i,i,n-1))
def gaps(p): return tuple(a-b for a,b in zip(p,p[1:]))
ins=[p+(0,) for k in range(13) for p in parts(k,3,4)]
feas=set()
for a,b in product(ins,repeat=2):
    vs=parts(sum(a)+sum(b),a[0]+b[0],5)
    if not vs: continue
    batch=np.array([a+b+v for v in vs],dtype=np.int32)
    for v,ok in zip(vs,np.all(batch@H5.T>=0,axis=1)):
        if ok: feas.add(gaps(a)+gaps(b)+gaps(v)+(v[-1],))
rays=[]
for y in sorted(feas-{(0,)*13},key=lambda p:(sum(p[:8]),p)):
    if not any(tuple(a-b for a,b in zip(y,r)) in feas for r in rays): rays.append(y)
print("rank-five pool",len(feas),"indecomposable directions tested",len(rays),flush=True)

lib=ct.CDLL(ctypes.util.find_library("isl"))
ptr=ct.c_void_p; ci=ct.c_int; cs=ct.c_char_p
def api(n,ret,*args):
    f=getattr(lib,"isl_"+n); f.restype=ret; f.argtypes=args
    return f
ctx=api("ctx_alloc",ptr)()
rd=api("basic_set_read_from_str",ptr,ptr,cs)
red=api("basic_set_remove_redundancies",ptr,ptr)
fromb=api("set_from_basic_set",ptr,ptr)
cp=api("set_copy",ptr,ptr); sub=api("set_subtract",ptr,ptr,ptr)
coal=api("set_coalesce",ptr,ptr); bd=api("set_is_bounded",ci,ptr)
empty=api("set_is_empty",ci,ptr)
mapread=api("map_read_from_str",ptr,ptr,cs); apply=api("set_apply",ptr,ptr,ptr)
free=api("set_free",ptr,ptr); nc=api("basic_set_n_constraint",ci,ptr)
cb=ct.CFUNCTYPE(ci,ptr,ptr)
foreach=api("set_foreach_point",ci,ptr,cb,ptr)
coord=api("point_get_coordinate_val",ptr,ptr,ci,ci)
num=api("val_get_num_si",ct.c_long,ptr)
vf=api("val_free",ptr,ptr); pf=api("point_free",ptr,ptr)

def boundary(y,t):
    # y=(two leading input gaps, four gaps of each tail, output last part)
    def tail(g,h): return tuple(h+sum(g[j:]) for j in range(5))
    a=tail(y[2:6],0); b=tail(y[6:10],0); v=tail(y[10:14],y[14])
    l=a[0]+y[0]; m=b[0]+y[1]
    return (l,)*3+a,(m,)*3+b,(l+m-t,)*3+v
E=np.eye(15,dtype=np.int32)
P=np.array([boundary([0]*15,1)]+[boundary(e,0) for e in E],
           dtype=np.int32).transpose(1,2,0)
trace=P[0].sum(0)+P[1].sum(0)-P[2].sum(0)
assert trace[0]==3 and trace[-1]==-5
gg=P[:,:7]-P[:,1:]
raw=[]
for arr,lb in [(H8@P.reshape(24,16),1),(P[:2,0],5),(P[2,7:8],1),
               ((P[0]+P[1]-P[2]).cumsum(0)[1:6],2),(gg[:,2],1)]:
    ar=arr.copy(); ar[:,0]-=lb
    raw.append(ar)
A0=np.vstack(raw)
A0=5*A0+A0[:,-1,None]*trace
A0=np.unique(A0,axis=0)

pool=[(1,0)+(0,)*13,(0,1)+(0,)*13]+[(0,0)+r for r in rays]
for r in pool:
    assert tabs(*boundary(r,0),1) and sum(trace[1:]*r)==0
pool.sort(key=lambda r:(min(sum(r[2:6])+r[0],sum(r[6:10])+r[1])>0,sum(r[:10]),r))

def compact(arr):
    den=np.gcd.reduce(np.abs(arr[:,1:]),axis=1)
    if np.any((den==0)&(arr[:,0]<0)): return None
    h=arr[den>0]//den[den>0,None]
    # Lexicographic row order by coefficients, then constant. Taking
    # the smallest constant keeps exactly the strongest parallel bound.
    h=h[np.lexsort((h[:,0],)+tuple(h[:,i] for i in range(h.shape[1]-1,0,-1)))]
    return h[np.r_[True,np.any(h[1:,1:]!=h[:-1,1:],axis=1)]]

def solve(zeros):
    drop={2+4*i+j for i,z in enumerate(zeros) for j in z}
    take=[i for i in range(15) if i not in drop]
    cols=[0]+[1+i for i in take]
    names=["x%d"%i for i in take]; vs=",".join(names)
    tailg=[i for i in take if 2<=i<=13]
    pos=np.array([(-1,)+tuple(map(int,E[i])) for i in tailg],dtype=np.int32)
    rows=compact(np.vstack([A0[:,cols],pos[:,cols]]))
    if rows is None: return "empty",0,(),None
    def expr(h):
        return str(h[0])+"".join(("+" if a>0 else "-")+str(abs(a))+"*"+s
                                for a,s in zip(h[1:],names) if a)
    con=[expr(trace[cols])+" = 0"]+[expr(h)+" >= 0" for h in rows]
    b=red(rd(ctx,("{ ["+vs+"] : "+" and ".join(con)+" }").encode())); assert b
    C=fromb(b)
    if empty(C): free(C); return "empty",0,(),None
    rr=[r for r in pool if not any(r[i] for i in drop)]
    rest=cp(C)
    for r in rr:
        y=np.array(r,dtype=int)[take]
        assert min(rows[:,1:]@y)>=0
        # The exact slab after this split is the union, over A_i r>0,
        # of 0<=c_i+A_i x<A_i r, intersected with the current rest.
        target=",".join(s+"+"+str(k) if k else s for s,k in zip(names,y))
        tr=mapread(ctx,("{ ["+vs+"] -> ["+target+"] }").encode())
        rest=coal(sub(rest,apply(cp(C),tr))); assert rest
    free(C)
    if bd(rest)!=1:
        free(rest); return "unbounded",0,tuple(rr),None
    pts=[]
    @cb
    def collect(pt,_):
        p=[0]*15
        for j,i in enumerate(take):
            v=coord(pt,3,j); p[i]=num(v); vf(v)
        pf(pt); pts.append(tuple(p)); return 0
    assert foreach(rest,collect,None)==0
    free(rest)
    digest=hashlib.sha256(); low=[]; best=None; hist=Counter()
    for y in sorted(pts):
        B=boundary(y,1); ts=tabs(*B,4); hist[y[-1]]+=1
        assert np.min(H8@np.array(sum(B,())))>=1
        digest.update(repr((y,ts)).encode()+b"\n")
        if len(ts)<4: low.append((y,B,ts))
        if best is None or y[-1]>best[0][-1]: best=(y,B,ts)
    if low: print("LOW terminal boundaries",zeros,low[:5],flush=True)
    return "low" if low else "covered",len(pts),tuple(rr),(digest.hexdigest(),best,sorted(hist.items()))

single=[(i,) for i in range(4)]
double=[(i,j) for i,j in combinations(range(4),2) if j>=i+2]
cells=[z for z in product(single+double,repeat=3)
       if sum(map(len,z))<=4 and z[0]<=z[1]]
cells.sort(key=lambda z:(sum(map(len,z)),len(set(z)),z))
print("ordered cells",sum(1+(a!=b) for a,b,c in cells),"input-swap representatives",len(cells),flush=True)
audit=hashlib.sha256(); cnt=Counter(); weighted=Counter(); bycost=Counter(); leaves=0; mx=0
for i,os in enumerate(cells):
    if time.monotonic()-start>242: break
    status,n,rr,info=solve(os)
    cnt[status]+=1; weighted[status]+=1+(os[0]!=os[1]); leaves+=n
    bycost[9+sum(map(len,os)),status]+=1
    audit.update(repr((os,status,n,rr,info[0] if info else None)).encode()+b"\n")
    if i<4 or i%10==0 or status not in ("covered","empty"):
        print("rep",i,os,status,"rays",len(rr),"leaves",n,
              "terminal delta_7 histogram",info[2] if info else None,
              "seconds",round(time.monotonic()-start,2),flush=True)
    if info and info[1] and info[1][0][-1]>mx:
        mx=info[1][0][-1]; print("maximum-s example",info[1],flush=True)
    if status=="low": break
print("TOTAL",dict(cnt),"ordered",dict(weighted),"by cost",dict(bycost),"leaves",leaves,
      "next index",sum(cnt.values()),"of",len(cells),"SHA256",audit.hexdigest(),
      "seconds",round(time.monotonic()-start,2),flush=True)
```
