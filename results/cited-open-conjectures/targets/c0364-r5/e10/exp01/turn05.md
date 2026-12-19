```python
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import accumulate
from collections import Counter
import random, time
import numpy as np
from pysat.solvers import Minisat22

start = time.monotonic()
lib = C.CDLL(find_library("isl"))
P, I, L = C.c_void_p, C.c_int, C.c_long
def bind(name, ret, *args):
    f = getattr(lib, "isl_"+name)
    f.restype, f.argtypes = ret, list(args)
    return f
ctx = bind("ctx_alloc", P)()
read = bind("set_read_from_str", P, P, C.c_char_p)
detect = bind("set_detect_equalities", P, P)
subset = bind("set_is_subset", I, P, P)
free = bind("set_free", P, P)
pfree = bind("point_free", P, P)
coord = bind("point_get_coordinate_val", P, P, I, I)
num = bind("val_get_num_si", L, P)
vfree = bind("val_free", P, P)
CB = C.CFUNCTYPE(I,P,P)
foreach = bind("set_foreach_point", I, P, CB, P)

@cache
def layout(n):
    keys = [(r,j) for r in range(2,n) for j in range(1,r)]
    idx = {p:i for i,p in enumerate(keys)}
    rh, edges, coeff, boundary = [], [], [], []
    def add(a,b,c,d):
        terms = [(a,1),(b,1),(c,-1),(d,-1)]
        edges.append(tuple(sorted((a,b))))
        rh.append(terms)
        coeff.append(tuple((idx[p],z) for p,z in terms if p in idx))
        boundary.append(tuple((p,z) for p,z in terms if p not in idx))
    for r in range(1,n+1):
        for j in range(1,r+1):
            if j<r:
                add((r,j),(r-1,j-1),(r,j-1),(r-1,j))
                add((r-1,j-1),(r-1,j),(r-2,j-1),(r,j))
            if j>=2:
                add((r-1,j-1),(r,j-1),(r-1,j-2),(r,j))
    assert len(set(edges))==3*n*(n-1)//2
    return keys, rh, edges, coeff, boundary

def edgevals(n,h):
    a,b,c = (tuple(accumulate(p+(0,)*(n-len(p)),initial=0)) for p in h)
    return {(r,j): a[r] if j==0 else c[r] if r==j else a[n]+b[j]
            for r in range(n+1) for j in range(r+1) if j==0 or j==r or r==n}
def offsets(n,h):
    e=edgevals(n,h)
    return tuple(sum(z*e[p] for p,z in t) for t in layout(n)[4])

@cache
def expr(terms):
    return "0"+"".join(("+" if s>0 else "-")+"x"+str(i) for i,s in terms)
def poly(n,d,skip=0):
    keys,_,_,coeff,_=layout(n)
    cond = [expr(a)+">="+str(-v) for i,(a,v) in enumerate(zip(coeff,d))
            if not (skip>>i&1) and (a or v<0)]
    text="{ ["+",".join("x"+str(i) for i in range(len(keys)))+"]"+(
        " : "+" and ".join(cond) if cond else "")+" }"
    p=read(ctx,text.encode())
    if not p: raise RuntimeError("parse")
    return p

def points(p,k):
    out=[]
    @CB
    def visit(pt,_):
        row=[]
        for i in range(k):
            v=coord(pt,3,i); row.append(num(v)); vfree(v)
        pfree(pt); out.append(row)
        return 0
    z=foreach(p,visit,None); free(p)
    if z!=0: raise RuntimeError("integer enumeration")
    return np.asarray(out,dtype=np.int64)

# Every coherent slack support is a union of supports of extreme rays
# of the nonnegative equilibrium cone. Only necessity is needed.
keys,rh,edges,coeff,_=layout(5)
ne=len(edges); full=(1<<ne)-1
eq=[]
for p in keys:
    for axis in (0,1):
        w=[(a[axis]+b[axis]-2*p[axis]) if p in (a,b) else 0 for a,b in edges]
        ident=Counter()
        for v,terms in zip(w,rh):
            for q,z in terms: ident[q]+=v*z
        assert not any(ident.values())
        eq.append(w)

def min_support(ms):
    out=[]
    for m in sorted(set(ms),key=lambda x:(x.bit_count(),x)):
        if not any((r&m)==r for r in out): out.append(m)
    return out

R={1<<i:tuple(w[i] for w in eq) for i in range(ne)}
for step in range(len(eq)):
    pos=[]; neg=[]; cand={}
    for m,x in R.items():
        if x[0]>0: pos.append((m,x))
        elif x[0]<0: neg.append((m,x))
        else: cand[m]=x[1:]
    for m,x in pos:
        for v,y in neg:
            k=m|v
            if k not in cand:
                cand[k]=tuple(x[0]*b-y[0]*a for a,b in zip(x[1:],y[1:]))
    R={m:cand[m] for m in min_support(cand)}
rays=sorted(R)
print("balanced extreme supports:",len(rays),Counter(m.bit_count() for m in rays),flush=True)

# Fine edge slacks after subdivision are zero inside coarse triangles,
# and equal to the full coarse slack on the two halves of each old edge.
fine=[]
for a,b in layout(10)[2]:
    even=lambda p: p[0]%2==0 and p[1]%2==0
    if not (even(a) or even(b)): fine.append(-1); continue
    if even(b): a,b=b,a
    e=tuple(sorted((tuple(v//2 for v in a),tuple(y-x//2 for x,y in zip(a,b)))))
    fine.append(edges.index(e))
assert Counter(fine)==Counter({-1:75,**{i:2 for i in range(ne)}})
h0={(r,j):(97*r+31*j+5*r*j+17*r*r*j)%139 for r in range(6) for j in range(r+1)}
h1={(r,j):h0[r//2,j//2]+h0[(r+1)//2,(j+1)//2] for r in range(11) for j in range(r+1)}
s0=[sum(z*h0[p] for p,z in t) for t in rh]
assert [sum(z*h1[p] for p,z in t) for t in layout(10)[1]]==[s0[i] if i>=0 else 0 for i in fine]

cnf=[]
for k,r in enumerate(rays,ne+1):
    for i in range(ne):
        if r>>i&1: cnf.append([-k,i+1])
for i in range(ne):
    cnf.append([-(i+1)]+[k for k,r in enumerate(rays,ne+1) if r>>i&1])

@cache
def parts(s,n,k):
    if not s: return ((),)
    if not n: return ()
    return tuple((v,)+p for v in range(1,min(s,k)+1) for p in parts(s-v,n-1,v))
def lr(h,cap=4):
    a,b,c=h
    if sum(a)<sum(b): a,b=b,a
    if any(len(p)>len(c) or any(x>y for x,y in zip(p,c)) for p in (a,b)): return 0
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
            if z>=cap: return cap
        return z
    return visit(0)

seeds=[]
for s in range(9,15):
    for c in parts(s,5,s):
        if len(c)!=5: continue
        for k in range(1,s//2+1):
            for a in parts(k,4,k):
                for b in parts(s-k,4,s-k):
                    if k==s-k and a>b: continue
                    if lr((a,b,c))==3: seeds.append((a,b,c))
seeds.sort(); random.Random(261021921).shuffle(seeds)
assert len(seeds)==208
D=lambda h:tuple(tuple(v for x in p for v in (x,x)) for p in h)
mat=np.zeros((len(keys),ne),dtype=np.int64)
for j,items in enumerate(coeff):
    for i,v in items: mat[i,j]=v
weights=2**np.arange(ne,dtype=np.int64)

def classify(b):
    d=offsets(5,b); dd=offsets(10,D(b))
    assert len(points(poly(5,d),6))==3
    assert len(points(poly(10,dd),36))==6
    # Enumerate ALL coarse integer points needing at most one extra unit
    # per inequality. The inclusion-minimal deficit masks are exact
    # enough to certify growth at t=1 for every containing support.
    X=points(poly(5,tuple(v+1 for v in d)),6)
    deficits=(X@mat+np.array(d)<0)@weights
    grow=min_support(int(x) for x in np.unique(deficits) if x)
    base=detect(poly(10,dd))
    def stable(m):
        skip=sum(1<<j for j,i in enumerate(fine) if i>=0 and m>>i&1)
        p=poly(10,dd,skip); result=subset(p,base); free(p)
        if result not in (0,1): raise RuntimeError("integer subset")
        return bool(result)
    def close(m):
        z=0
        for r in rays:
            if r&m==r: z|=r
        return z
    nstable=0
    try:
        with Minisat22(bootstrap_with=cnf) as sat:
            for g in grow: sat.add_clause([-(i+1) for i in range(ne) if g>>i&1])
            sat.set_phases(list(range(1,ne+len(rays)+1)))
            def model():
                return sum(1<<(v-1) for v in sat.get_model() if 1<=v<=ne)
            while sat.solve():
                m=model()
                for i in range(ne):
                    if not (m>>i&1) and sat.solve(assumptions=[k+1 for k in range(ne) if m>>k&1]+[i+1]):
                        m=model()
                assert close(m)==m and not any(g&m==g for g in grow)
                if not stable(m):
                    for i in range(ne):
                        if m>>i&1:
                            q=close(m^(1<<i))
                            if not stable(q): m=q
                    return len(X),len(grow),nstable,m
                nstable+=1
                sat.add_clause([i+1 for i in range(ne) if not (m>>i&1)])
            return len(X),len(grow),nstable,None
    finally:
        free(base)

covered=[]; residual=[]; counts=Counter()
for i,b in enumerate(seeds):
    x,g,k,m=classify(b)
    counts["expanded points"]+=x; counts["growth cuts"]+=g; counts["maximal stable checks"]+=k
    if m is None: covered.append(i)
    else:
        residual.append((i,m))
        if len(residual)<=4:
            print("unresolved support (not a counterexample)",i,b,hex(m),flush=True)
    if i<3 or (i+1)%10==0:
        print("seeds",i+1,"covered for ALL directions",len(covered),"residual",len(residual),
              "last profile",(x,g,k),"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>230: break
print("FINAL seed prefix",i+1,"fully covered",len(covered),"residual indices/masks",residual,
      "totals",dict(counts),flush=True)
```
