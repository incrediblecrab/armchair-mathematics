```python
from itertools import combinations, permutations, product
from functools import lru_cache, reduce
from collections import Counter
from math import gcd
import ctypes as ct, ctypes.util, hashlib, time
import numpy as np

# Remove the delta_7=1 condition from the six middle-block permutations:
# keep only delta_1=1, with no restriction on which Horn slacks tie it.
# Without the end tie, reversal is NOT used as a symmetry.
start=time.monotonic()
@lru_cache(maxsize=40000)
def tabs(l,m,n,cap):
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n))
        or any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    N=len(n); out=[]; path=[]
    def visit(i,used,prev):
        if i==N:
            out.append(tuple(path))
            return
        w=n[i]-l[i]
        # The right-to-left lattice word reads all k before this row's
        # k-1. Thus the usable multiplicity is bounded using previous rows.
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
                path.pop()
                return
            top=lim[k]
            if i:
                top=min(top,off+(prev[k-1] if k else 0)-(w-left))
            for x in range(max(0,left-suf[k+1]),min(top,left)+1):
                acc.append(x); row(k+1,left-x); acc.pop()
                if len(out)==cap: break
        if w<=suf[0]: row(0,w)
    visit(0,(0,)*N,())
    return tuple(out)

def hornmat(n):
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
H8=hornmat(8); H7=hornmat(7)
assert len(H8)==8499
perms=sorted(permutations((1,2,3)))
def tail(o,x,y,z):
    i,j,k=o
    return (x+y+z,)*i+(y+z,)*j+(z,)*k+(0,)
def boundary(os,y,t):
    u,v,i,j,k,l,m,n,e,f,g,s=map(int,y)
    L=tail(os[0],i,j,k); M=tail(os[1],l,m,n)
    V=tuple(a+s for a in tail(os[2],e,f,g))
    return ((u+L[0],)+L,(v+M[0],)+M,(u+v+L[0]+M[0]-t,)+V)
E=np.eye(12,dtype=np.int32); Z=(0,)*12
def raypool(os):
    # For delta_1=0 the tail is a seven-row product. Generate small
    # directions using ALL seven-row Horn inequalities; individually
    # certify each retained direction with an integral tableau as well.
    feas=set()
    U=[v for v in product(range(4),repeat=3) if sum(v)<=3]
    for a,b in product(U,repeat=2):
        L=tail(os[0],*a); M=tail(os[1],*b)
        width=L[0]+M[0]; area=sum(L)+sum(M)
        pool=[]; vals=[]
        for e in range(width+1):
            for f in range(width-e+1):
                for g in range(width-e-f+1):
                    V=tail(os[2],e,f,g)
                    s,r=divmod(area-sum(V),7)
                    if r or s<0 or V[0]+s>width: continue
                    w=tuple(z+s for z in V)
                    vals.append(L+M+w); pool.append((0,0)+a+b+(e,f,g,s))
        if pool:
            mask=np.all(H7@np.array(vals,dtype=np.int32).T>=0,axis=0)
            feas.update(p for p,ok in zip(pool,mask) if ok)
    rays=[]
    for y in sorted(feas-{Z},key=lambda z:(sum(z[2:8]),z)):
        if not any(tuple(a-b for a,b in zip(y,r)) in feas for r in rays):
            rays.append(y)
    rays=[tuple(map(int,E[i])) for i in (0,1)]+rays
    for y in rays: assert tabs(*boundary(os,y,0),1)
    return rays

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
xs=["x%d"%i for i in range(12)]; vs=",".join(xs)
def expr(row):
    return str(row[0])+"".join(("+" if a>0 else "-")+str(abs(a))+"*"+s
                                for a,s in zip(row[1:],xs) if a)
def solve(os):
    P=np.array([boundary(os,Z,1)]+[boundary(os,e,0) for e in E],
               dtype=np.int32).transpose(1,2,0)
    trace=P[0].sum(0)+P[1].sum(0)-P[2].sum(0)
    assert trace[0]==1 and trace[-1]==-7
    gaps=P[:,:7]-P[:,1:]
    raw=[(H8@P.reshape(24,13),1),(P[:2,0],5),(P[2,7:8],1),
         (np.array([g for g in gaps.reshape(-1,13) if np.any(g)]),1),
         ((P[0]+P[1]-P[2]).cumsum(0)[1:6],2)]
    arr=[]
    for a,k in raw:
        a=a.copy(); a[:,0]-=k
        arr.append(7*a+a[:,-1,None]*trace)
    A=np.unique(np.vstack(arr),axis=0)
    by={}
    for h in A:
        den=reduce(gcd,map(abs,map(int,h[1:])),0)
        if not den:
            if h[0]<0: return "empty",0,(),None
        else:
            a=tuple(int(v)//den for v in h[1:])
            c=int(h[0])//den; by[a]=min(by.get(a,c),c)
    rows=sorted((c,)+a for a,c in by.items())
    con=[expr(trace)+" = 0"]+[expr(h)+" >= 0" for h in rows]
    b=red(rd(ctx,("{ ["+vs+"] : "+" and ".join(con)+" }").encode())); assert b
    nrow=nc(b); C=fromb(b)
    if empty(C): free(C); return "empty",0,(),None
    rays=raypool(os); A=np.array(rows,dtype=np.int32)[:,1:]
    assert all(min(A@r)>=0 for r in rays)
    rest=cp(C)
    for r in rays:
        target=",".join(s+"+"+str(k) if k else s for s,k in zip(xs,r))
        tr=mapread(ctx,("{ ["+vs+"] -> ["+target+"] }").encode())
        rest=coal(sub(rest,apply(cp(C),tr))); assert rest
    free(C)
    if bd(rest)!=1:
        free(rest); return "unbounded remainder",0,tuple(rays),None
    pts=[]
    @cb
    def collect(pt,_):
        p=[]
        for i in range(12):
            v=coord(pt,3,i); p.append(num(v)); vf(v)
        pf(pt); pts.append(tuple(p)); return 0
    assert foreach(rest,collect,None)==0
    free(rest)
    digest=hashlib.sha256(); low=[]; best=None; hist=Counter()
    for y in sorted(pts):
        B=boundary(os,y,1); ts=tabs(*B,4); hist[y[-1]]+=1
        digest.update(repr((y,ts)).encode()+b"\n")
        if len(ts)<4: low.append((y,B,ts))
        if best is None or y[-1]>best[0][-1]: best=(y,B,ts)
    if low: print("LOW",os,low[:5],flush=True)
    return ("low" if low else "covered"),len(pts),tuple(rays),(nrow,digest.hexdigest(),best,sorted(hist.items()))

reps=[(a,b,c) for a,b,c in product(perms,repeat=3) if a<=b]
# Diagonal supports first, then the asymmetric supports.
reps.sort(key=lambda t:(len(set(t)),t))
print("one-unit-facet reps",len(reps),"seven-row Horn inequalities",len(H7),flush=True)
cnt=Counter(); weighted=Counter(); leaves=0; audit=hashlib.sha256(); mx=0
for i,os in enumerate(reps):
    if time.monotonic()-start>235: break
    status,n,rr,info=solve(os)
    cnt[status]+=1; weighted[status]+=(1 if os[0]==os[1] else 2); leaves+=n
    audit.update(repr((os,status,n,rr,info[:2] if info else None)).encode()+b"\n")
    if i<6 or i%5==0 or status not in ("covered","empty"):
        print("rep",i,os,status,"rays",len(rr),"leaves",n,
              "terminal delta_7 histogram",info[3] if info else None,
              "seconds",round(time.monotonic()-start,2),flush=True)
    if info and info[2] and info[2][0][-1]>mx:
        mx=info[2][0][-1]; print("new maximum terminal delta_7",info[2],flush=True)
    if status=="low": break
print("TOTAL",dict(cnt),"ordered",dict(weighted),"enumerated leaves",leaves,
      "next representative",reps[sum(cnt.values())] if sum(cnt.values())<len(reps) else None,
      "SHA256",audit.hexdigest(),"seconds",round(time.monotonic()-start,2),flush=True)
```
