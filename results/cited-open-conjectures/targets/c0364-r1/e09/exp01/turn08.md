```python
from itertools import combinations, permutations, product
from functools import lru_cache, reduce
from collections import Counter
from math import gcd
import ctypes as ct, ctypes.util, hashlib, time
import numpy as np

# Positive leading gaps on BOTH inputs, with the unrestricted unit tie
# delta_1=delta_7=1. Rows 2..7 on each side have block lengths 3,2,1
# in independent orders. All positive gaps, including the two end gaps,
# are unbounded. Total equal-block cost is 12. Do not exclude non-Weyl ties.
start=time.monotonic()
@lru_cache(maxsize=60000)
def tabs(l,m,n,cap):
    if (sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n))
        or any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (l,m,n))):
        return ()
    cells=[(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    t={}; u=[0]*len(m); out=[]
    def visit(k):
        if k==len(cells):
            out.append(tuple("".join(str(1+t[i,j]) for j in range(l[i],n[i]))
                             for i in range(len(n))))
            return
        i,j=cells[k]
        for s in range(t.get((i-1,j),-1)+1,min(i,t.get((i,j+1),len(m)-1))+1):
            if u[s]==m[s] or (s and u[s]>=u[s-1]): continue
            t[i,j]=s; u[s]+=1
            visit(k+1)
            u[s]-=1; del t[i,j]
            if len(out)==cap: break
    visit(0)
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
H8=hornmat(8); assert len(H8)==8499
perms=sorted(permutations((1,2,3)))
def mid(o,x,y):
    i,j,k=o
    return (x+y,)*i+(y,)*j+(0,)*k
def boundary(os,y,t):
    u,v,a,b,i,j,k,l,e,f,s=map(int,y)
    L=tuple(z+a for z in mid(os[0],i,j))
    M=tuple(z+b for z in mid(os[1],k,l))
    V=tuple(z+s+a+b for z in mid(os[2],e,f))
    return ((u+L[0],)+L+(0,), (v+M[0],)+M+(0,),
            (u+v+L[0]+M[0]-t,)+V+(t,))
E=np.eye(11,dtype=int); Z=(0,)*11
def raypool(os):
    feas=set()
    for i,j,k,l in product(range(4),repeat=4):
        if i+j>3 or k+l>3: continue
        L=mid(os[0],i,j); M=mid(os[1],k,l)
        w=i+j+k+l
        for e in range(w+1):
            for f in range(w-e+1):
                V=mid(os[2],e,f); rem=sum(L)+sum(M)-sum(V)
                if rem<0 or rem%6: continue
                s=rem//6
                if s+e+f>w: continue
                if tabs(L,M,tuple(z+s for z in V),1):
                    feas.add((0,0,0,0,i,j,k,l,e,f,s))
    rays=[]
    for y in sorted(feas-{Z},key=lambda z:(sum(z[4:8]),z)):
        if not any(tuple(a-b for a,b in zip(y,r)) in feas for r in rays):
            rays.append(y)
    rays=[tuple(map(int,E[i])) for i in range(4)]+rays
    for y in rays:
        B=boundary(os,y,0)
        assert tabs(*B,1) and B[0][0]+B[1][0]==B[2][0] and B[2][-1]==0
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
copy=api("set_copy",ptr,ptr)
sub=api("set_subtract",ptr,ptr,ptr)
coal=api("set_coalesce",ptr,ptr)
bd=api("set_is_bounded",ci,ptr); empty=api("set_is_empty",ci,ptr)
mapread=api("map_read_from_str",ptr,ptr,cs)
apply=api("set_apply",ptr,ptr,ptr); free=api("set_free",ptr,ptr)
nc=api("basic_set_n_constraint",ci,ptr)
cb=ct.CFUNCTYPE(ci,ptr,ptr)
foreach=api("set_foreach_point",ci,ptr,cb,ptr)
coord=api("point_get_coordinate_val",ptr,ptr,ci,ci)
num=api("val_get_num_si",ct.c_long,ptr)
vf=api("val_free",ptr,ptr); pf=api("point_free",ptr,ptr)
xs=["x%d"%i for i in range(11)]; vs=",".join(xs)
def expr(row):
    return str(row[0])+"".join(("+" if a>0 else "-")+str(abs(a))+"*"+s
                                for a,s in zip(row[1:],xs) if a)
def cell(os):
    P=np.array([boundary(os,Z,1)]+[boundary(os,e,0) for e in E],
               dtype=np.int32).transpose(1,2,0)
    trace=P[0].sum(0)+P[1].sum(0)-P[2].sum(0)
    assert trace[0]==0 and trace[-1]==-6
    gaps=P[:,:7]-P[:,1:]
    raw=[(H8@P.reshape(24,12),1)]
    raw.append((np.array([g for g in gaps.reshape(-1,12) if np.any(g)]),1))
    raw.append((P[:2,0],5))
    raw.append(((P[0]+P[1]-P[2]).cumsum(0)[1:6],2))
    arr=[]
    for a,k in raw:
        a=a.copy(); a[:,0]-=k
        # Canonicalize coefficients modulo trace, eliminating x10 from
        # inequalities only. Keep the integer variable and its equality.
        a=6*a+a[:,-1,None]*trace
        assert np.all(a[:,-1]==0)
        arr.append(a)
    A=np.unique(np.vstack(arr),axis=0)
    by={}
    for h in A:
        den=reduce(gcd,map(abs,map(int,h[1:])),0)
        if not den:
            if h[0]<0: return "empty",0,(),None
        else:
            a=tuple(int(v)//den for v in h[1:])
            c=int(h[0])//den
            by[a]=min(by.get(a,c),c)
    rows=sorted((c,)+a for a,c in by.items())
    con=[expr(trace)+" = 0"]+[expr(h)+" >= 0" for h in rows]
    b=red(rd(ctx,("{ ["+vs+"] : "+" and ".join(con)+" }").encode())); assert b
    nrow=nc(b); C=fromb(b)
    if empty(C):
        free(C); return "empty",0,(),None
    rays=raypool(os); A=np.array(rows,dtype=np.int32)[:,1:]
    assert all(min(A@r)>=0 for r in rays)
    rest=copy(C)
    for r in rays:
        # Exact slab split: intersect rest with union_i {0<=c_i+A_i x<A_i r}.
        target=",".join(s+"+"+str(k) if k else s for s,k in zip(xs,r))
        tr=mapread(ctx,("{ ["+vs+"] -> ["+target+"] }").encode())
        rest=coal(sub(rest,apply(copy(C),tr))); assert rest
    free(C)
    if bd(rest)!=1:
        free(rest); return "unbounded remainder",0,tuple(rays),None
    pts=[]
    @cb
    def collect(pt,_):
        p=[]
        for i in range(11):
            v=coord(pt,3,i); p.append(num(v)); vf(v)
        pf(pt); pts.append(tuple(p)); return 0
    assert foreach(rest,collect,None)==0
    free(rest)
    digest=hashlib.sha256(); low=[]; best=None
    for y in sorted(pts):
        B=boundary(os,y,1); ts=tabs(*B,4)
        digest.update(repr((y,ts)).encode()+b"\n")
        if len(ts)<4: low.append((y,B,ts))
        if best is None: best=(y,B,ts)
    if low:
        print("LOW terminal boundaries",os,low[:4],flush=True)
    return "low" if low else "covered",len(pts),tuple(rays),(nrow,digest.hexdigest(),best)

# Input swap and simultaneous duality reverse the middle blocks. Duality
# replaces each partition by its reversed complement; use compatible
# rectangular shifts and renormalize both inputs. It swaps delta_i and
# delta_(8-i), and preserves input widths, cost, strictness, and counts.
def orbit(t):
    a,b,c=t
    return {(a,b,c),(b,a,c),(a[::-1],b[::-1],c[::-1]),(b[::-1],a[::-1],c[::-1])}
reps=sorted({min(orbit(t)) for t in product(perms,repeat=3)})
print("ordered cells",6**3,"orbit representatives",len(reps),flush=True)
counts=Counter(); weighted=Counter(); leaves=0; raycounts=Counter(); dig=hashlib.sha256()
for i,os in enumerate(reps):
    if time.monotonic()-start>245: break
    status,n,rr,info=cell(os)
    counts[status]+=1; weighted[status]+=len(orbit(os)); leaves+=n
    raycounts[len(rr)]+=1
    dig.update(repr((os,status,n,rr,info[:2] if info else None)).encode()+b"\n")
    if i<3 or i%8==0 or status not in ("covered","empty"):
        print("rep",i,os,status,"rays",len(rr),"leaves",n,
              "certificate",info[:2] if info else None,
              "seconds",round(time.monotonic()-start,2),flush=True)
    if i==0 and info: print("first terminal certificate",info[2],flush=True)
    if status=="low": break
print("TOTAL",dict(counts),"ordered",dict(weighted),"enumerated terminal points",leaves,
      "ray-count histogram",sorted(raycounts.items()),"audit SHA256",dig.hexdigest(),
      "seconds",round(time.monotonic()-start,2),flush=True)
```
