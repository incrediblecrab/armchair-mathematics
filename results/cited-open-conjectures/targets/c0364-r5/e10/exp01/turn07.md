```python
import ctypes as C
from ctypes.util import find_library
from functools import cache
from itertools import accumulate, zip_longest
from collections import Counter
import random
import numpy as np
from pysat.solvers import Minisat22

# Resolve the actual threshold values on the 11 exceptional seed-support
# tests. B=A on these seeds by the preceding integer UNSAT checks.
P,I,L=C.c_void_p,C.c_int,C.c_long
lib=C.CDLL(find_library("isl"))
def bind(name,ret,*args):
    f=getattr(lib,"isl_"+name)
    f.restype,f.argtypes=ret,list(args)
    return f
ctx=bind("ctx_alloc",P)()
read=bind("set_read_from_str",P,P,C.c_char_p)
copy=bind("set_copy",P,P)
minus=bind("set_subtract",P,P,P)
free=bind("set_free",P,P)
sample=bind("set_sample_point",P,P)
void=bind("point_is_void",I,P)
coord=bind("point_get_coordinate_val",P,P,I,I)
num=bind("val_get_num_si",L,P)
vf=bind("val_free",P,P); pf=bind("point_free",P,P)
CB=C.CFUNCTYPE(I,P,P)
foreach=bind("set_foreach_point",I,P,CB,P)
def poly(n,cond):
    txt="{ ["+",".join("x"+str(i) for i in range(n))+"]"+(
        " : "+" and ".join(cond) if cond else "")+" }"
    p=read(ctx,txt.encode())
    if not p: raise RuntimeError(txt)
    return p
def coords(pt,n):
    v=[]
    for j in range(n):
        k=coord(pt,3,j); v.append(num(k)); vf(k)
    pf(pt)
    return tuple(v)
def one(p,n):
    pt=sample(p)
    assert pt
    z=void(pt); assert z in (0,1)
    if z: pf(pt); return None
    return coords(pt,n)
def allpts(p,n):
    out=[]
    @CB
    def visit(pt,_):
        out.append(coords(pt,n)); return 0
    z=foreach(p,visit,None); free(p); assert z==0
    return out

@cache
def layout(n):
    keys=[(r,j) for r in range(2,n) for j in range(1,r)]
    idx={v:i for i,v in enumerate(keys)}
    rh=[]; edges=[]; mat=[]; boundary=[]
    def add(a,b,c,d):
        terms=((a,1),(b,1),(c,-1),(d,-1))
        rh.append(terms); edges.append(tuple(sorted((a,b))))
        mat.append(tuple((idx[p],z) for p,z in terms if p in idx))
        boundary.append(tuple((p,z) for p,z in terms if p not in idx))
    for r in range(1,n+1):
        for j in range(1,r+1):
            if j<r:
                add((r,j),(r-1,j-1),(r,j-1),(r-1,j))
                add((r-1,j-1),(r-1,j),(r-2,j-1),(r,j))
            if j>=2:
                add((r-1,j-1),(r,j-1),(r-1,j-2),(r,j))
    return keys,rh,edges,mat,boundary
def offset(n,h):
    a,b,c=(tuple(accumulate(p+(0,)*(n-len(p)),initial=0)) for p in h)
    def val(r,j): return a[r] if j==0 else c[r] if r==j else a[n]+b[j]
    return tuple(sum(z*val(*p) for p,z in ts) for ts in layout(n)[4])
def expr(ts):
    return "0"+"".join(("+" if k==1 else "-")+"x"+str(i) for i,k in ts)
def hive(n,d,skip=0):
    keys,_,_,mt,_=layout(n)
    return poly(len(keys),[expr(a)+">="+str(-v) for i,(a,v) in enumerate(zip(mt,d))
                           if not skip>>i&1 and (a or v<0)])

keys,rh,edges,mat,_=layout(5)
ne=len(edges); assert ne==30
eq=[]
for p in keys:
    for axis in (0,1):
        eq.append([a[axis]+b[axis]-2*p[axis] if p in (a,b) else 0 for a,b in edges])
def minimal(ms):
    keep=[]
    for m in sorted(set(ms),key=lambda x:(x.bit_count(),x)):
        if not any((g&m)==g for g in keep): keep.append(m)
    return keep
R={1<<i:tuple(w[i] for w in eq) for i in range(ne)}
for _ in eq:
    pos=[]; neg=[]; cand={}
    for m,x in R.items():
        if x[0]>0: pos.append((m,x))
        elif x[0]<0: neg.append((m,x))
        else: cand[m]=x[1:]
    for m,x in pos:
        for q,y in neg:
            if m|q not in cand:
                cand[m|q]=tuple(x[0]*b-y[0]*a for a,b in zip(x[1:],y[1:]))
    R={m:cand[m] for m in minimal(cand)}
rays=sorted(R); assert len(rays)==45
cnf=[[-k,i+1] for k,r in enumerate(rays,31) for i in range(ne) if r>>i&1]
cnf += [[-i-1]+[k for k,r in enumerate(rays,31) if r>>i&1] for i in range(ne)]
bits=lambda m:[i for i in range(ne) if m>>i&1]
def maximal(avoid):
    with Minisat22(bootstrap_with=cnf) as sat:
        for m in avoid: sat.add_clause([-i-1 for i in bits(m)])
        sat.set_phases(list(range(1,76)))
        def model(): return sum(1<<(v-1) for v in sat.get_model() if 1<=v<=ne)
        while sat.solve():
            m=model()
            for i in range(ne):
                if not m>>i&1 and sat.solve(assumptions=[k+1 for k in bits(m)]+[i+1]):
                    m=model()
            yield m
            sat.add_clause([i+1 for i in bits(~m)])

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

seeds=[(a,b,c) for s in range(9,15) for c in parts(s,5,s) if len(c)==5
       for k in range(1,s//2+1) for a in parts(k,4,k) for b in parts(s-k,4,s-k)
       if (k!=s-k or a<=b) and lr((a,b,c),4)==3]
seeds.sort(); random.Random(261021921).shuffle(seeds)
assert len(seeds)==208
M=np.zeros((6,ne),dtype=np.int64)
for j,items in enumerate(mat):
    for i,v in items: M[i,j]=v
W=2**np.arange(ne,dtype=np.int64)
def deficits(d):
    X=np.array(allpts(hive(5,tuple(v+2 for v in d)),6))
    v=-(X@M+np.array(d))
    pairs=set((int(x),int(y)) for x,y in zip((v>=1)@W,(v>=2)@W) if x)
    cuts=[]
    for x,y in sorted(pairs,key=lambda p:(p[0].bit_count()+p[1].bit_count(),p)):
        if not any(g&x==g and h&y==h for g,h in cuts): cuts.append((x,y))
    return cuts
def integrate(s):
    V={(0,0):0,(1,0):0,(1,1):0}
    # Complete a rhombus whenever its three other vertex heights are known.
    while len(V)<21:
        old=len(V)
        for t,k in zip(rh,s):
            missing=[(p,z) for p,z in t if p not in V]
            if len(missing)==1:
                p,z=missing[0]
                V[p]=z*(k-sum(w*V[q] for q,w in t if q in V))
        assert old<len(V)
    assert tuple(sum(z*V[p] for p,z in t) for t in rh)==s
    a=[V[r,0]-V[r-1,0] for r in range(1,6)]
    b=[V[5,j]-V[5,j-1] for j in range(1,6)]
    c=[V[r,r]-V[r-1,r-1] for r in range(1,6)]
    def norm(p,k):
        p=[v-k for v in p]
        assert min(p)>=0 and p==sorted(p,reverse=True)
        return tuple(v for v in p if v)
    return norm(a,a[-1]),norm(b,b[-1]),norm(c,a[-1]+b[-1])
def combine(h,u,t):
    return tuple(tuple(x+t*y for x,y in zip_longest(a,b,fillvalue=0))
                 for a,b in zip(h,u))
def conjugate(h):
    return tuple(tuple(sum(x>=i for x in p) for i in range(1,max(p,default=0)+1)) for p in h)
def stretch(h,m): return tuple(tuple(m*x for x in p) for p in h)

total=Counter(); examples=[]
indices=[33,35,43,52,84,103,120,143,174,178,183]
for bi in indices:
    h=seeds[bi]; d=offset(5,h); base=hive(5,d); cuts=deficits(d)
    hard=[(x,y) for x,y in cuts if y]
    assert len(hard)==1
    lo,hi=hard[0]; local=Counter()
    # If the support contains no entire deficit pattern through level two,
    # dropping *all* its inequalities must still leave the original fiber.
    for m in maximal([x for x,y in cuts]):
        v=one(minus(hive(5,d,m),copy(base)),6)
        if v is not None:
            print("RESIDUAL beyond t=2",bi,hex(m),v,flush=True)
            raise SystemExit
        local["infinity boxes"]+=1
    # The only possible delay is now t=2. For each eligible support box,
    # force one of its required double deficits to have slack exactly one.
    for m in maximal([x for x,y in cuts if not y]):
        if lo&m!=lo: continue
        for i in bits(hi):
            cond=[expr([(j,v) for j,v in enumerate(w) if v])+"=0" for w in eq]
            cond+=["x%d%s"%(j,(">=1" if lo>>j&1 else ">=0") if m>>j&1 else "=0")
                   for j in range(ne)]
            cond+=["x%d=1"%i]
            q=poly(ne,cond)
            while True:
                s=one(copy(q),ne)
                if s is None:
                    local["infeasible delay boxes"]+=1
                    break
                x=one(minus(hive(5,tuple(a+b for a,b in zip(d,s))),copy(base)),6)
                if x is not None:
                    loss=np.maximum(0,-(np.array(x)@M+np.array(d))).tolist()
                    local["one-step witness cuts"]+=1
                else:
                    supp=sum(1<<j for j,v in enumerate(s) if v)
                    # If the homogeneous zero-slack system admits a move,
                    # a multiple of the direction has >1 hive, so c(u)!=1.
                    zero=hive(5,(0,)*ne)
                    w=one(minus(hive(5,(0,)*ne,supp),zero),6)
                    if w is None:
                        u=integrate(s)
                        assert lr(u,2)==1
                        counts=[]
                        for t in (0,1,2):
                            X=conjugate(combine(h,u,t))
                            counts.append((lr(X),lr(stretch(X,2))))
                        assert counts[:2]==[(3,6),(3,6)] and counts[2][0]>=4 and counts[2][1]>=7
                        examples.append((bi,h,u,counts))
                        local["realized delay boxes"]+=1
                        break
                    loss=[int(v<0) for v in np.array(w)@M]
                    local["nonrigid support cuts"]+=1
                assert any(loss) and all(j<=k for j,k in zip(loss,s))
                q=minus(q,poly(ne,["x%d>=%d"%(j,v) for j,v in enumerate(loss) if v]))
            free(q)
    free(base); total.update(local)
    print("seed",bi,dict(local),flush=True)
print("totals",dict(total),"distinct seeds realizing A=B=2",sorted({v[0] for v in examples}))
print("explicit delayed rays and independent conjugated LR counts:",examples[:4],flush=True)
```
