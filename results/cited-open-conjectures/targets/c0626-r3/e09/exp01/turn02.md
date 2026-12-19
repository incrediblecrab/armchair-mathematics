```python
from itertools import product, permutations, combinations
from functools import lru_cache
from math import comb, prod
import numpy as np
import tempfile, os, time

start=time.monotonic()
I=tuple(range(8))
AG=[tuple(t^(a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0) for x in I)
    for a,b,c in permutations(range(1,8),3) if a^b!=c for t in I]
aff=[tuple(((s&x).bit_count()^(s>>3))&1 for x in I) for s in range(16)]
P=list(combinations(range(19),2))
def pivots(rows):
    d={}
    for r in rows:
        while r:
            j=r.bit_length()-1
            if j not in d:
                d[j]=r
                break
            r^=d[j]
    return d
def null(d,n):
    out=[]
    for f in range(n):
        if f in d: continue
        x=1<<f
        for j,r in sorted(d.items()):
            if (r&x).bit_count()&1: x|=1<<j
        out.append(x)
    return out
def wt(a):
    w=wt.table
    return w[a&255]+w[(a>>8)&255]+w[(a>>16)&255]
wt.table=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
deg=wt(np.arange(1<<19,dtype=np.uint32))
R=np.flatnonzero(deg==14)
def setup(p):
    labels=[i for i in I for _ in range(p[i])]
    piv={}; free=[]; inds=[]
    for i,c in enumerate(labels):
        a,b=c|8,1<<i
        while a:
            j=a.bit_length()-1
            if j not in piv:
                piv[j]=a,b
                break
            l,r=piv[j]; a^=l; b^=r
        if not a:
            free.append(b); inds.append(i)
    assert len(free)==20 and inds[-1]==23
    x=np.zeros(1<<19,dtype=np.uint32)
    for j,b in enumerate(free[:-1]):
        k=1<<j; x[k:2*k]=x[:k]^b
    h=(wt(x)&7)==4
    for j in range(3):
        m=sum(1<<i for i,c in enumerate(labels) if (c>>j)&1)
        h &= (wt(x&m)&2)==0
    for j in range(19):
        a=h.reshape(-1,2,1<<j); a[:,1,:]^=a[:,0,:]
    assert not h[deg>12].any()
    A=np.empty((len(R),171),dtype=np.uint8)
    for k,(i,j) in enumerate(P):
        b=(1<<i)|(1<<j)
        A[:,k]=((R&b)==b)&h[R^b]
    rows=list(pivots(int.from_bytes(z.tobytes(),'little') for z in np.packbits(A,axis=1,bitorder="little")).values())
    Ms=[]
    for r in rows:
        M=[0]*19
        for k,(i,j) in enumerate(P):
            if (r>>k)&1: M[i]|=1<<j; M[j]|=1<<i
        Ms.append(M)
    def lift(x):
        return sum(((x>>j)&1)<<i for j,i in enumerate(inds[:-1]))|((x.bit_count()&1)<<23)
    return Ms,free[:-1],lift

def gens(group):
    G={I}; gs=[]
    for f in group:
        if f in G: continue
        gs.append(f)
        todo=list(G)
        while todo:
            x=todo.pop()
            for g in gs:
                y=tuple(x[i] for i in g)
                if y not in G: G.add(y); todo.append(y)
    assert len(G)==len(group)
    return gs

shift=[[sum(1<<(16*a+b) for a,b in product(range(16),repeat=2) if aff[a][i]+2*aff[b][i]==j)
        for j in range(4)] for i in I]
def recolor(x,f):
    return sum(((x>>(4*f[i]))&15)<<(4*i) for i in range(4))
@lru_cache(None)
def options(i,x):
    d={}
    for s in range(4):
        y=recolor(x,[j^s for j in range(4)])
        d[y]=d.get(y,0)|shift[i][s]
    return sorted(d.items())
def norm(t):
    m=(1<<256)-1; out=[]
    for i,x in enumerate(t):
        for y,s in options(i,x):
            if m&s:
                m &= s; out.append(y); break
    return tuple(out)
@lru_cache(None)
def swap(x): return recolor(x,(0,2,1,3))
@lru_cache(None)
def shear(x): return recolor(x,(0,1,3,2))

def run(ps):
    p=tuple(map(int,ps)); Ms,free,lift=setup(p)
    stab=[f for f in AG if tuple(p[i] for i in f)==p]; gs=gens(stab)
    offs=[sum(p[:i]) for i in I]; whole=[((1<<n)-1)<<b for n,b in zip(p,offs)]
    seen=set(); partial=set(); ordered=0; rawus=0; contributing=0; vmax=0
    for w in product(*(range(n+1) for n in p)):
        if sum(w)%2 or w in seen: continue
        orb=set()
        for f in stab:
            q=tuple(w[i] for i in f)
            for s in aff:
                orb.add(tuple(n-k if t else k for n,k,t in zip(p,q,s)))
        seen.update(orb)
        um=sum(((1<<n)-1)<<b for n,b in zip(w,offs))
        U=sum(((um&b).bit_count()%2)<<j for j,b in enumerate(free))
        if not U: continue
        rawus+=1
        used=[i for i in range(19) if (U>>i)&1]
        def linear_rows():
            for M in Ms:
                r=0
                for i in used: r^=M[i]
                yield r
        V=null(pivots(linear_rows()),19)
        assert any(V)
        if len(V)==1: continue
        contributing+=1; vmax=max(vmax,len(V))
        mult=sum(prod(comb(n,k) for n,k in zip(p,z)) for z in orb)
        assert mult%16==0
        ordered+=(mult//16)*((1<<len(V))-2)
        B=[lift(v) for v in V]; u0=lift(U); v=0
        cells=[(m&~um,m&um,(n-k)+16*k) for m,n,k in zip(whole,p,w)]
        joint=set()
        for g in range(1,1<<len(V)):
            v^=B[(g&-g).bit_length()-1]
            if v!=u0:
                joint.add(tuple(c+255*(v&a).bit_count()+4080*(v&b).bit_count() for a,b,c in cells))
        partial.update(norm(t) for t in joint)
    assert ordered%6==0
    print(ps,"nullity",171-len(Ms),"planes",ordered//6,"u_orbits",rawus,
          "contributing",contributing,"max_v_dim",vmax,"preorbits",len(partial),flush=True)
    classes=[]; initial=len(partial)
    while partial:
        first=partial.pop(); todo=[first]; orb={first}
        while todo:
            t=todo.pop()
            images=[tuple(t[i] for i in f) for f in gs]
            images.extend((tuple(swap(x) for x in t),tuple(shear(x) for x in t)))
            for z in images:
                y=norm(z)
                if y not in orb: orb.add(y); todo.append(y)
        partial.difference_update(orb)
        classes.append(min(orb))
    print("  inequivalent tag planes",len(classes),"elapsed",round(time.monotonic()-start,1),flush=True)
    return sorted(classes)

profiles="03343443 11133555 11153355 22333344 33333333 11151555 11115555".split()
# The five other profiles had no planes in turn 1.
fd,path=tempfile.mkstemp(prefix="egz24_tagorbits_",suffix=".txt")
with os.fdopen(fd,"w") as out:
    print("tag orbit file",path,flush=True)
    for ps in profiles:
        tags=run(ps)
        for t in tags:
            print(ps,*t,file=out)
        out.flush()
        if len(tags)<=12:
            print("  joint histograms (packed in four nibbles)",tags,flush=True)
```
