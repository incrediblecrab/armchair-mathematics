```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct, ctypes.util, hashlib, time
import numpy as np

# Remove the delta_7=1 tie from all seven support cells of the last run.
# The same cells now have three coupled, unbounded parameters p,q,s,
# with delta=(1,2,3,p,q,2s,s). This includes both leading input plateaus.
start=time.monotonic()
@lru_cache(None)
def tabs(l,m,v,cap):
    if sum(l)+sum(m)!=sum(v) or any(x>y for x,y in zip(l,v)): return ()
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,l[i]-1,-1)]
    tab={}; u=[0]*len(m); out=[]
    def visit(k):
        if k==len(cells):
            out.append(tuple("".join(str(1+tab[i,j]) for j in range(l[i],v[i]))
                             for i in range(len(v))))
            return
        i,j=cells[k]
        for s in range(tab.get((i-1,j),-1)+1,min(i,tab.get((i,j+1),len(m)-1))+1):
            if u[s]==m[s] or (s and u[s]>=u[s-1]): continue
            tab[i,j]=s; u[s]+=1
            visit(k+1)
            u[s]-=1; del tab[i,j]
            if len(out)==cap: break
    visit(0)
    return tuple(out)

N=11
Z=(0,)*N
E=[tuple(int(i==j) for j in range(N)) for i in range(N)]
def boundary(y,t):
    a=tuple(y[:4]); b=tuple(y[4:8]); p,q,s=y[8:]
    d=(0,t,2*t,3*t,p,q,2*s,s,0)
    def side(g):
        g=(0,0)+g+(0,)
        return tuple(sum(g[i:]) for i in range(8))
    l,m=side(a),side(b)
    v=tuple(l[i]+m[i]+d[i]-d[i+1] for i in range(8))
    return l,m,v

P=np.array([boundary(Z,1)]+[boundary(e,0) for e in E],dtype=int).transpose(1,2,0)
horn=set(); nh=0
for r in range(1,8):
    S=list(combinations(range(8),r))
    sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
    by={}
    for s in S: by.setdefault(sum(sh[s]),[]).append(s)
    val={s:P[:,s,:].sum(axis=1) for s in S}
    for i,j in product(S,repeat=2):
        for k in by.get(sum(sh[i])+sum(sh[j]),()):
            if len(tabs(sh[i],sh[j],sh[k],2))==1:
                nh+=1
                w=val[i][0]+val[j][1]-val[k][2]; w[0]-=1
                horn.add(tuple(map(int,w)))
assert nh==8499

# Enumerate feasible recession boundaries from the rank-five tail, then
# discard sums. Width three is merely a source of rays: completeness of
# the unbounded-cell exclusion will depend ONLY on exact boundedness.
@lru_cache(None)
def outputs(area,top):
    return tuple((i,j,k,s,s) for s in range(area//5+1)
                 for k in range(s,top+1) for j in range(k,top+1)
                 if j<=(i:=area-2*s-k-j)<=top)
def gp(w):
    return w[0]-w[1],w[1]-w[2],w[2]-w[3]
inputs=sorted((i,j,k,0,0) for i in range(4) for j in range(i+1) for k in range(j+1))
feas=set()
for a,b in product(inputs,repeat=2):
    for w in outputs(sum(a)+sum(b),a[0]+b[0]):
        if not tabs(a,b,w,1): continue
        p=a[0]+b[0]-w[0]; q=p+a[1]+b[1]-w[1]
        feas.add((0,)+gp(a)+(0,)+gp(b)+(p,q,w[4]))
rays=[]
for y in sorted(feas-{Z},key=lambda v:(sum(v[:8]),v)):
    if not any(tuple(a-b for a,b in zip(y,r)) in feas for r in rays):
        rays.append(y)
rays=sorted(rays+[E[0],E[4]],key=lambda v:(int(any(v[8:])),sum(v[:8]),v))
for y in rays:
    l,m,v=boundary(y,0)
    assert l[0]+m[0]==v[0] and tabs(l,m,v,1)
print("rank-five tail feasible generators pool",len(feas),"rays",len(rays),
      "rays in subtraction order",rays,flush=True)

lib=ct.CDLL(ctypes.util.find_library("isl"))
ptr=ct.c_void_p; string=ct.c_char_p; integer=ct.c_int
def api(n,ret,*args):
    f=getattr(lib,"isl_"+n); f.restype=ret; f.argtypes=args
    return f
ctx=api("ctx_alloc",ptr)()
read=api("basic_set_read_from_str",ptr,ptr,string)
reduce_=api("basic_set_remove_redundancies",ptr,ptr)
frombasic=api("set_from_basic_set",ptr,ptr)
copy=api("set_copy",ptr,ptr)
sub=api("set_subtract",ptr,ptr,ptr)
coal=api("set_coalesce",ptr,ptr)
bounded=api("set_is_bounded",integer,ptr)
npcs=api("set_n_basic_set",integer,ptr)
getmap=api("map_read_from_str",ptr,ptr,string)
apply=api("set_apply",ptr,ptr,ptr)
free=api("set_free",ptr,ptr)
cb=ct.CFUNCTYPE(integer,ptr,ptr)
foreach=api("set_foreach_point",integer,ptr,cb,ptr)
coord=api("point_get_coordinate_val",ptr,ptr,integer,integer)
num=api("val_get_num_si",ct.c_long,ptr)
valfree=api("val_free",ptr,ptr)
ptfree=api("point_free",ptr,ptr)
names=["x"+str(i) for i in range(N)]; vs=",".join(names)
def text(row):
    return str(row[0])+"".join(("+" if a>0 else "-")+str(abs(a))+"*"+s
                                for a,s in zip(row[1:],names) if a)+" >= 0"
def positive(row,k):
    row=list(map(int,row)); row[0]-=k
    return tuple(row)

def cell(extra):
    rows=set(horn)
    for side,j in product(range(3),range(2,6)):
        gap=P[side,j]-P[side,j+1]
        if (side,j+1)==extra:
            rows.add(tuple(gap)); rows.add(tuple(-gap))
        else:
            rows.add(positive(gap,1))
    for side in (0,1): rows.add(positive(P[side,0],5))
    rows.update([(-2,)+E[8],(-2,)+E[9],(-1,)+E[10]])
    by={}
    for h in rows:
        a=tuple(map(int,h[1:])); c=int(h[0])
        if not any(a): assert c>=0
        else: by[a]=min(c,by.get(a,c))
    rows=sorted((c,)+a for a,c in by.items())
    A=np.array(rows,dtype=int)[:,1:]
    rr=[y for y in rays if min(A@np.array(y))>=0]
    b=reduce_(read(ctx,("{ ["+vs+"] : "+" and ".join(map(text,rows))+" }").encode()))
    assert b
    C=frombasic(b); rest=copy(C)
    # Slab data are reproducible without a choice of facet presentation:
    # at split r use all rows (c,A) above having Ar>0, retaining their
    # union of 0<=c+Ax<Ar intersected with the previous remainder.
    for ri,y in enumerate(rr):
        target=",".join(s+"+"+str(k) if k else s for s,k in zip(names,y))
        tr=getmap(ctx,("{ ["+vs+"] -> ["+target+"] }").encode())
        rest=coal(sub(rest,apply(copy(C),tr)))
        assert rest
    bd=bounded(rest)
    print("extra",extra,"rays",len(rr),"pieces",npcs(rest),"bounded",bd,flush=True)
    if bd!=1:
        free(C); free(rest)
        return
    pts=[]
    @cb
    def collect(pt,_):
        y=[]
        for i in range(N):
            v=coord(pt,3,i); y.append(num(v)); valfree(v)
        pts.append(tuple(y)); ptfree(pt)
        return 0
    assert foreach(rest,collect,None)==0
    free(C); free(rest)
    cert=hashlib.sha256(); low=[]; cnt=Counter(); by_s=Counter()
    for y in sorted(pts):
        l,m,v=boundary(y,1)
        ts=tabs(l,m,v,4)
        cnt[len(ts)]+=1; by_s[y[-1]]+=1
        cert.update(repr((y,ts)).encode()+b"\n")
        if len(ts)<4: low.append((y,l,m,v,ts))
    print("leaves",len(pts),"by terminal delta_7",sorted(by_s.items()),
          "capped counts",dict(cnt),"leaf/tableau SHA256",cert.hexdigest(),
          "low leaves",low[:5],"seconds",round(time.monotonic()-start,2),flush=True)
    if pts:
        y=max(pts,key=lambda v:(v[-1],v))
        print("explicit maximal-s example",y,boundary(y,1),tabs(*boundary(y,1),4),flush=True)
    return len(pts),len(low)

total=Counter()
# Smaller cells first; input swaps are checked rather than presumed.
for extra in [(2,5),(2,4),(0,4),(1,4),(0,5),(1,5),None]:
    result=cell(extra)
    if result is not None:
        total["bounded cells"]+=1; total["leaves"]+=result[0]; total["low"]+=result[1]
print("TOTAL",dict(total),flush=True)
```
