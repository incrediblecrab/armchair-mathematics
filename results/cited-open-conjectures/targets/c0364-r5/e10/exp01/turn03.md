```python
from functools import cache
from itertools import accumulate
from collections import Counter
from ctypes.util import find_library
import ctypes as C
import random, time

# Self-contained: no files from previous runs are required.
start = time.monotonic()

@cache
def parts(s, n, top):
    if not s:
        return ((),)
    if not n:
        return ()
    return tuple((v,) + p for v in range(1, min(s, top) + 1)
                 for p in parts(s-v, n-1, v))

def lr(h, cap=None):
    a,b,c = h
    if sum(a) < sum(b):
        a,b = b,a
    if sum(a)+sum(b) != sum(c) or any(
        len(p)>len(c) or any(x>y for x,y in zip(p,c)) for p in (a,b)
    ):
        return 0
    a = a+(0,)*(len(c)-len(a))
    cells = [(r,j) for r in range(len(c)) for j in range(c[r]-1,a[r]-1,-1)]
    index = {x:i for i,x in enumerate(cells)}
    bounds = [(index.get((r-1,j),-1),index.get((r,j+1),-1))
              for r,j in cells]
    word, used = [0]*len(cells), [0]*len(b)
    def visit(i):
        if i == len(cells):
            return 1
        up,right = bounds[i]
        lo = word[up]+1 if up>=0 else 0
        hi = word[right] if right>=0 else len(b)-1
        ans = 0
        for v in range(lo,hi+1):
            if used[v]==b[v] or (v and used[v]==used[v-1]):
                continue
            word[i]=v
            used[v]+=1
            ans+=visit(i+1)
            used[v]-=1
            if cap is not None and ans>=cap:
                return cap
        return ans
    return visit(0)

seeds,dirs=[],[]
for s in range(2,15):
    for nu in parts(s,5,s):
        seed_ok = len(nu)==5 and s>=9
        dir_ok = s<=10 and nu[0]>=2
        if not (seed_ok or dir_ok):
            continue
        for k in range(1,s//2+1):
            for l in parts(k,4,k):
                for m in parts(s-k,4,s-k):
                    if k==s-k and l>m:
                        continue
                    h=(l,m,nu)
                    v=lr(h,4)
                    if seed_ok and v==3: seeds.append(h)
                    if dir_ok and v==1: dirs.append(h)
assert (len(seeds),len(dirs))==(208,1945)
rng=random.Random(261021921)
S=rng.sample(sorted(seeds),24)
U=[]
for growth in sorted({u[2][0] for u in dirs},reverse=True):
    group=sorted(u for u in dirs if u[2][0]==growth)
    U.extend(rng.sample(group,min(5,len(group))))

def D(h):
    return tuple(tuple(y for x in p for y in (x,x)) for p in h)

assert all(lr(D(b))==6 for b in S)
print("Rebuilt sample:",len(S),len(U),"all seed counts (3,6)",flush=True)

lib=C.CDLL(find_library("isl"))
P,I,L=C.c_void_p,C.c_int,C.c_long
def bind(name,ret,*args):
    f=getattr(lib,"isl_"+name)
    f.restype,f.argtypes=ret,list(args)
    return f
ctx=bind("ctx_alloc",P)()
read=bind("set_read_from_str",P,P,C.c_char_p)
detect=bind("set_detect_equalities",P,P)
subset=bind("set_is_subset",I,P,P)
sample=bind("set_sample_point",P,P)
coord=bind("point_get_coordinate_val",P,P,I,I)
num=bind("val_get_num_si",L,P)
vfree=bind("val_free",P,P)
pfree=bind("point_free",P,P)
sfree=bind("set_free",P,P)

@cache
def layout(n):
    keys=[(r,j) for r in range(2,n) for j in range(1,r)]
    idx={k:i for i,k in enumerate(keys)}
    rh=[]
    def add(*terms):
        a,edge={},[]
        for sign,r,j in terms:
            j=min(r,j)
            if (r,j) in idx:
                i=idx[r,j]
                a[i]=a.get(i,0)+sign
            else:
                edge.append((sign,r,j))
        rh.append((tuple(sorted((i,x) for i,x in a.items() if x)),edge))
    for r in range(1,n+1):
        for j in range(1,r+1):
            add((1,r,j),(-1,r,j-1),(-1,r-1,j),(1,r-1,j-1))
            if r>=2:
                add((1,r-1,j-1),(-1,r-2,j-1),(-1,r,j),(1,r-1,j))
            if j>=2:
                add((1,r-1,j-1),(-1,r-1,j-2),(-1,r,j),(1,r,j-1))
    return keys,rh

@cache
def offset(n,h):
    a,b,c=(tuple(accumulate(p+(0,)*(n-len(p)),initial=0)) for p in h)
    def edge(r,j):
        if j==0: return a[r]
        if r==j: return c[r]
        assert r==n
        return a[n]+b[j]
    return tuple(sum(s*edge(r,j) for s,r,j in e) for _,e in layout(n)[1])

@cache
def expr(terms):
    return "0"+"".join(("+" if k>0 else "-")+
                       (str(abs(k))+"*" if abs(k)!=1 else "")+"x"+str(i)
                       for i,k in terms)

def poly(n,d,mask=None):
    keys,rh=layout(n)
    bounds={}
    for i,((a,_),v) in enumerate(zip(rh,d)):
        if (mask is not None and not mask[i]) or (not a and v>=0):
            continue
        bounds[a]=min(bounds.get(a,v),v)
    cond=" and ".join(expr(a)+">="+str(-v) for a,v in bounds.items())
    text="{ ["+",".join("x"+str(i) for i in range(len(keys)))+"]"+(
        " : "+cond if cond else "")+" }"
    p=read(ctx,text.encode())
    if not p: raise RuntimeError(text)
    return p

@cache
def basepoly(n,b):
    p=detect(poly(n,offset(n,b)))
    if not p: raise RuntimeError("base equality detection")
    return p

@cache
def slack(n,u):
    pt=sample(poly(n,offset(n,u)))
    if not pt: raise RuntimeError("direction sampling")
    x=[]
    for i in range(len(layout(n)[0])):
        v=coord(pt,3,i)
        if not v: raise RuntimeError("direction coordinate")
        x.append(num(v))
        vfree(v)
    pfree(pt)
    s=tuple(v+sum(k*x[i] for i,k in a)
            for v,(a,_) in zip(offset(n,u),layout(n)[1]))
    assert min(s)>=0
    return s

def first_extra(n,b,u):
    d,s=offset(n,b),slack(n,u)
    p0=basepoly(n,b)
    def unchanged(p):
        try:
            v=subset(p,p0)
            if v not in (0,1): raise RuntimeError("integer subset test")
            return bool(v)
        finally:
            sfree(p)
    def at(t):
        return unchanged(poly(n,tuple(x+t*y for x,y in zip(d,s))))
    if not at(1):
        return 1
    # In translated hive coordinates the union over ALL t>=0 is obtained
    # by retaining precisely the zero-slack direction inequalities.
    if unchanged(poly(n,d,tuple(v==0 for v in s))):
        return float("inf")
    lo,hi=1,2
    while at(hi):
        lo,hi=hi,2*hi
    while hi-lo>1:
        mid=(lo+hi)//2
        if at(mid): lo=mid
        else: hi=mid
    return hi

def combine(b,u,t):
    from itertools import zip_longest
    return tuple(tuple(x+t*y for x,y in zip_longest(p,q,fillvalue=0))
                 for p,q in zip(b,u))

def conjugate(h):
    return tuple(tuple(sum(x>=i for x in p) for i in range(1,p[0]+1)) for p in h)

stats,examples=Counter(),{}
for i,b in enumerate(S):
    for j,u in enumerate(U):
        A=first_extra(5,b,u)
        # When A=1 the conjugated unit fiber at 1 has >=4 lattice
        # points. Its 2-fold sumset has >=7; the doubled count at 0 is 6.
        B=1 if A==1 else first_extra(10,D(b),D(u))
        stats[A,B]+=1
        examples.setdefault((A,B),(b,u))
        if B<A:
            X=conjugate(combine(b,u,B))
            X2=tuple(tuple(2*v for v in p) for p in X)
            print("WITNESS",b,u,A,B,"X",X,"independent LR counts",lr(X),lr(X2),flush=True)
            raise SystemExit
    if i%4==3:
        print("seeds finished",i+1,"thresholds",dict(stats),
              "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235:
        break
print("exact threshold histogram",dict(stats),"representatives",examples,flush=True)
```
