```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import ctypes as ct
import ctypes.util, hashlib, time
import numpy as np

# Unrestricted tied support cells, rather than a box of deficit profiles.
# All three partitions have blocks 3|1|1|1|2, optionally deleting one
# internal gap (4 or 5) on one side. delta_1=delta_7=1 forces
# delta=(1,2,3,p,q,2,1); p and q are adjacent and have NO upper bound.
start=time.monotonic()
@lru_cache(None)
def lr(l,m,v,cap=2):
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

def parts(y,rec=False):
    a=tuple(y[:4]); b=tuple(y[4:8]); p,q=y[8:]
    t=int(not rec)
    d=(0,t,2*t,3*t,p,q,2*t,t,0)
    def partition(g):
        g=(0,0)+g+(0,)
        return tuple(sum(g[i:]) for i in range(8))
    l,m=partition(a),partition(b)
    v=tuple(l[i]+m[i]+d[i]-d[i+1] for i in range(8))
    return l,m,v

Z=(0,)*10
E=tuple(tuple(int(i==j) for j in range(10)) for i in range(10))
B0=np.array(parts(Z),dtype=int)
BE=np.array([parts(e,True) for e in E],dtype=int)
# Inequality row (constant, 10 coefficients), always interpreted >=0.
P=np.concatenate([B0[None,:,:],BE]).transpose(1,2,0)
horn=set(); nh=0
for r in range(1,8):
    S=list(combinations(range(8),r))
    sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
    by={}
    for s in S: by.setdefault(sum(sh[s]),[]).append(s)
    val={s:P[:,s,:].sum(axis=1) for s in S}
    for i,j in product(S,repeat=2):
        for k in by.get(sum(sh[i])+sum(sh[j]),()):
            if lr(sh[i],sh[j],sh[k]):
                if len(lr(sh[i],sh[j],sh[k]))!=1: continue
                nh+=1
                w=val[i][0]+val[j][1]-val[k][2]
                w=w.copy(); w[0]-=1
                horn.add(tuple(map(int,w)))
assert nh==8499
print("Horn rows",nh,"distinct on slice",len(horn),flush=True)

# Exact ISL operations; use only the current process's library/context.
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
ncon=api("basic_set_n_constraint",integer,ptr)
foreach_type=ct.CFUNCTYPE(integer,ptr,ptr)
foreach=api("set_foreach_point",integer,ptr,foreach_type,ptr)
coord=api("point_get_coordinate_val",ptr,ptr,integer,integer)
num=api("val_get_num_si",ct.c_long,ptr)
valfree=api("val_free",ptr,ptr)
ptfree=api("point_free",ptr,ptr)
names=["x"+str(i) for i in range(10)]
vs=",".join(names)
def text(row):
    return str(row[0])+"".join(("+" if a>0 else "-")+str(abs(a))+"*"+s
                                for a,s in zip(row[1:],names) if a)+" >= 0"
def positive(row,k):
    row=list(map(int,row)); row[0]-=k
    return tuple(row)

# Paired columns first. Remaining rays come from the four possible
# products of two fundamental columns in the three middle rows 4,5,6.
# Boundedness is checked, NOT inferred from presumed ray completeness.
rays=list(E[:8])
for i,j in product((1,2),repeat=2):
    a=tuple(int(k<i) for k in range(3)); b=tuple(int(k<j) for k in range(3))
    for w in product(range(3),repeat=3):
        if not (w[0]>=w[1]>=w[2] and lr(a,b,w)): continue
        p=a[0]+b[0]-w[0]; q=p+a[1]+b[1]-w[1]
        if not (p or q): continue
        y=[0]*10; y[i]=y[4+j]=1; y[8:]=p,q
        rays.append(tuple(y))
rays=list(dict.fromkeys(rays))
for y in rays:
    l,m,v=parts(y,True)
    assert lr(l,m,v,1) and v[0]==l[0]+m[0] and v[-1]==0
print("delta_1=delta_7=0 rays",rays,flush=True)

def cell(extra):
    rows=set(horn)
    for side,j in product(range(3),range(2,6)):
        gap=P[side,j]-P[side,j+1]
        if (side,j+1)==extra:
            rows.add(tuple(gap)); rows.add(tuple(-gap))
        else:
            rows.add(positive(gap,1))
    for side in (0,1): rows.add(positive(P[side,0],5))
    for i in (8,9): rows.add((-2,)+E[i])
    # Parallel rows: keep only the strongest lower bound.
    by={}
    for h in rows:
        a=tuple(map(int,h[1:])); c=int(h[0])
        if not any(a):
            assert c>=0
        else: by[a]=min(c,by.get(a,c))
    rows=sorted((c,)+a for a,c in by.items())
    A=np.array(rows,dtype=int)[:,1:]
    rr=[y for y in rays if min(A@np.array(y))>=0]
    b=reduce_(read(ctx,("{ ["+vs+"] : "+" and ".join(map(text,rows))+" }").encode()))
    assert b
    nc=ncon(b); C=frombasic(b)
    rest=copy(C)
    # After ray r the retained slabs are exactly the union over A_i r>0
    # of 0 <= c_i + A_i x < A_i r, intersected with the previous rest.
    for y in rr:
        target=",".join(s+"+"+str(k) if k else s for s,k in zip(names,y))
        tr=getmap(ctx,("{ ["+vs+"] -> ["+target+"] }").encode())
        rest=coal(sub(rest,apply(copy(C),tr)))
        assert rest
    bd=bounded(rest)
    print("extra zero",extra,"reduced constraints",nc,"rays",len(rr),
          "terminal pieces",npcs(rest),"bounded",bd,flush=True)
    if bd!=1:
        free(C); free(rest)
        return
    pts=[]
    @foreach_type
    def collect(pt,_):
        y=[]
        for i in range(10):
            v=coord(pt,3,i); y.append(num(v)); valfree(v)
        pts.append(tuple(y)); ptfree(pt)
        return 0
    assert foreach(rest,collect,None)==0
    free(C); free(rest)
    cert=hashlib.sha256(); low=[]; cnt=Counter()
    for y in sorted(pts):
        l,m,v=parts(y)
        tabs=lr(l,m,v,4)
        cnt[len(tabs)]+=1
        cert.update(repr((y,tabs)).encode()+b"\n")
        if len(tabs)<4: low.append((y,l,m,v,tabs))
    print("leaves",len(pts),"capped counts",dict(cnt),"leaf/tableau SHA256",cert.hexdigest(),
          "first certificate",(min(pts),lr(*parts(min(pts)),4)) if pts else None,
          "low leaves",low[:3],"seconds",round(time.monotonic()-start,2),flush=True)

for extra in [None,(0,4),(0,5),(1,4),(1,5),(2,4),(2,5)]:
    cell(extra)
```
