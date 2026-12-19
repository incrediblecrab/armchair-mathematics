```python
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import accumulate, zip_longest
from collections import Counter, defaultdict
import time, random

start = time.monotonic()
@cache
def parts(s,n,k):
    if not s: return ((),)
    if not n: return ()
    return tuple((v,)+p for v in range(1,min(s,k)+1) for p in parts(s-v,n-1,v))

def lr(h,cap=None):
    a,b,c=h
    if sum(a)<sum(b): a,b=b,a
    if sum(a)+sum(b)!=sum(c) or any(len(p)>len(c) or any(x>y for x,y in zip(p,c)) for p in (a,b)):
        return 0
    a=a+(0,)*(len(c)-len(a))
    cells=[(r,j) for r in range(len(c)) for j in range(c[r]-1,a[r]-1,-1)]
    idx={v:i for i,v in enumerate(cells)}
    nb=[(idx.get((r-1,j),-1),idx.get((r,j+1),-1)) for r,j in cells]
    word=[0]*len(cells); used=[0]*len(b)
    def visit(i):
        if i==len(cells): return 1
        up,rt=nb[i]; z=0
        for v in range(word[up]+1 if up>=0 else 0,(word[rt] if rt>=0 else len(b)-1)+1):
            if used[v]==b[v] or (v and used[v]==used[v-1]): continue
            word[i]=v; used[v]+=1
            z+=visit(i+1); used[v]-=1
            if cap is not None and z>=cap: return cap
        return z
    return visit(0)

def D(h):
    return tuple(tuple(v for x in p for v in (x,x)) for p in h)
def conj(h):
    return tuple(tuple(sum(x>=i for x in p) for i in range(1,p[0]+1)) for p in h)
def ray(b,u,t):
    return tuple(tuple(x+t*y for x,y in zip_longest(p,v,fillvalue=0)) for p,v in zip(b,u))

seeds=[]; dirs=set()
for k in range(2,15):
    for c in parts(k,5,k):
        sb=len(c)==5 and k>=9; du=k<=10 and c[0]>=2
        if not (sb or du): continue
        for i in range(1,k//2+1):
            for a in parts(i,4,i):
                for b in parts(k-i,4,k-i):
                    if i==k-i and a>b: continue
                    h=(a,b,c); v=lr(h,4)
                    if sb and v==3: seeds.append(h)
                    if du and v==1: dirs.update([h,(b,a,c)])
dirs=sorted(dirs,key=lambda u:(-u[2][0],u))
seeds=sorted(seeds)
random.Random(261021921).shuffle(seeds)
print("pool, with both input orientations for directions:",len(seeds),len(dirs),flush=True)

lib=C.CDLL(find_library("isl"))
P,I,L=C.c_void_p,C.c_int,C.c_long
def bind(name,ret,*args):
    f=getattr(lib,"isl_"+name); f.restype=ret; f.argtypes=list(args)
    return f
ctx=bind("ctx_alloc",P)()
read=bind("set_read_from_str",P,P,C.c_char_p)
copy=bind("set_copy",P,P)
free=bind("set_free",P,P)
detect=bind("set_detect_equalities",P,P)
subtract=bind("set_subtract",P,P,P)
subset=bind("set_is_subset",I,P,P)
sample=bind("set_sample_point",P,P)
void=bind("point_is_void",I,P)
coord=bind("point_get_coordinate_val",P,P,I,I)
num=bind("val_get_num_si",L,P)
vfree=bind("val_free",P,P)
pfree=bind("point_free",P,P)

@cache
def layout(n):
    keys=tuple((r,j) for r in range(2,n) for j in range(1,r))
    index={k:i for i,k in enumerate(keys)}
    rh=[]
    def add(*terms):
        a=Counter(); e=[]
        for s,r,j in terms:
            j=min(r,j)
            if (r,j) in index: a[index[r,j]]+=s
            else: e.append((s,r,j))
        rh.append((tuple(sorted((i,z) for i,z in a.items() if z)),e))
    for r in range(1,n+1):
        for j in range(1,r+1):
            add((1,r,j),(-1,r,j-1),(-1,r-1,j),(1,r-1,j-1))
            if r>=2: add((1,r-1,j-1),(-1,r-2,j-1),(-1,r,j),(1,r-1,j))
            if j>=2: add((1,r-1,j-1),(-1,r-1,j-2),(-1,r,j),(1,r,j-1))
    return keys,rh

def boundary(n,h):
    a,b,c=(tuple(accumulate(p+(0,)*(n-len(p)),initial=0)) for p in h)
    return {(r,j):(a[r] if j==0 else c[r] if r==j else a[n]+b[j])
            for r in range(n+1) for j in range(r+1) if j==0 or r==j or r==n}

def offset(n,h):
    edge=boundary(n,h)
    return tuple(sum(s*edge[r,j] for s,r,j in e) for _,e in layout(n)[1])

@cache
def expr(terms):
    return "0"+"".join(("+" if k>0 else "-")+
                       (str(abs(k))+"*" if abs(k)!=1 else "")+"x"+str(i) for i,k in terms)
def poly(n,d,relax=0):
    keys,rh=layout(n); bounds={}
    for i,((a,_),v) in enumerate(zip(rh,d)):
        if relax>>i&1 or (not a and v>=0): continue
        bounds[a]=min(bounds.get(a,v),v)
    cond=" and ".join(expr(a)+">="+str(-v) for a,v in bounds.items())
    text="{ ["+",".join("x"+str(i) for i in range(len(keys)))+"]"+(" : "+cond if cond else "")+" }"
    p=read(ctx,text.encode())
    if not p: raise RuntimeError("parse")
    return p

def getpoint(p,n):
    if not p: raise RuntimeError("null set")
    pt=sample(p)
    if not pt: raise RuntimeError("null sample")
    try:
        v=void(pt)
        if v==1: return None
        if v!=0: raise RuntimeError("void error")
        x=[]
        for i in range(len(layout(n)[0])):
            c=coord(pt,3,i); x.append(num(c)); vfree(c)
        return tuple(x)
    finally: pfree(pt)

def values(n,d,x):
    return tuple(v+sum(k*x[i] for i,k in a) for v,(a,_) in zip(d,layout(n)[1]))
def mask(n,s):
    return sum(1<<i for i,(v,(a,_)) in enumerate(zip(s,layout(n)[1])) if a and v>0)

def direction(u,check=False):
    d=offset(5,u); x=getpoint(poly(5,d),5)
    assert x is not None
    h=boundary(5,u); h.update(zip(layout(5)[0],x))
    # Linear interpolation on the triangular subdivision: 2H at old
    # vertices, and the sum of endpoint values at each edge midpoint.
    y=tuple(h[r//2,j//2]+h[(r+1)//2,(j+1)//2] for r,j in layout(10)[0])
    d2=offset(10,D(u)); s=values(5,d,x); z=values(10,d2,y)
    assert min(s)>=0 and min(z)>=0
    if check: assert getpoint(poly(10,d2),10)==y
    return s,z

groups=defaultdict(list)
for j,u in enumerate(dirs):
    s,z=direction(u,j%311==0)
    groups[mask(5,s),mask(10,z)].append((u,s,z))
order=sorted(groups,key=lambda pair:(-pair[1].bit_count(),-pair[0].bit_count(),pair))
print("distinct coarse/fine support pairs:",len(order),"setup seconds",round(time.monotonic()-start,1),flush=True)

def inside(p,q):
    try:
        ans=subset(p,q)
        if ans not in (0,1): raise RuntimeError("subset error")
        return bool(ans)
    finally: free(p)

def first(n,d,s,p0):
    m=mask(n,s)
    if inside(poly(n,d,m),p0): return float("inf")
    def same(t): return inside(poly(n,tuple(x+t*y for x,y in zip(d,s))),p0)
    lo,hi=0,1
    while same(hi): lo,hi=hi,2*hi
    while hi-lo>1:
        mid=(lo+hi)//2
        if same(mid): lo=mid
        else: hi=mid
    return hi

stats=Counter(); skipped=Counter(); solves=Counter(); finished=0
for bi,b in enumerate(seeds):
    base2=lr(D(b),7)
    if base2==7:
        x=conj(b)
        print("BASE WITNESS",b,x,lr(x),lr(tuple(tuple(2*v for v in p) for p in x)),flush=True)
        break
    if base2!=6:
        skipped[base2]+=1
        continue
    d=offset(5,b); d2=offset(10,D(b))
    p0=detect(poly(5,d)); p2=detect(poly(10,d2))
    grow=[]; stable=[]
    for m,f in order:
        batch=groups[m,f]
        if any((w&m)==w for w in grow):
            stats[1,1]+=len(batch); continue
        if any((f&w)==f for w in stable):
            stats["inf","inf"]+=len(batch); continue
        # Test even the smallest positive integer slack on each enabled
        # inequality. A new point yields a reusable one-step certificate.
        q=poly(5,tuple(v+((m>>i)&1) for i,v in enumerate(d)))
        x=getpoint(subtract(q,copy(p0)),5); solves["one-step"]+=1
        if x is not None:
            v=values(5,d,x)
            need=sum(1<<i for i,a in enumerate(v) if a<0)
            assert min(v)==-1 and need and (m&need)==need
            grow.append(need)
            stats[1,1]+=len(batch); continue
        # Stable at double on this entire face implies stable for every
        # sub-support. Four unit points would force >=7 doubled points.
        solves["all-t"]+=1
        if inside(poly(10,d2,f),p2):
            stable.append(f)
            stats["inf","inf"]+=len(batch); continue
        for u,s,z in batch:
            solves["fallback"]+=1
            A=first(5,d,s,p0); B=first(10,d2,z,p2)
            stats[A,B]+=1
            if B<A:
                X=conj(ray(b,u,B))
                print("WITNESS",b,u,A,B,X,lr(X),lr(tuple(tuple(2*v for v in p) for p in X)),flush=True)
                raise SystemExit
    free(p0); free(p2); finished+=1
    if finished in (1,5,10) or finished%25==0:
        print("seeds",finished,"hist",dict(stats),"solves",dict(solves),
              "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235: break
print("FINAL: processed seed indices 0 through",bi,"completed",finished,
      "other seed doubled counts",dict(skipped),"thresholds",dict(stats),"solves",dict(solves),flush=True)
```
