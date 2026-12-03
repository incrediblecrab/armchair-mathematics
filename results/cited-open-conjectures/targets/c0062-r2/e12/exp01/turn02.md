```python
from pathlib import Path
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import pickle, struct, time

work = Path("/tmp/mac17-bf8cpb7s")
with (work/"pre.pkl").open("rb") as f:
    P, strict, remaining, parents, E, height = pickle.load(f)
assert height < 2**31
start = time.monotonic()

@cache
def cells(p):
    return {(i,j):(v-j-1, sum(x>j for x in p[i+1:]))
            for i,v in enumerate(p) for j in range(v)}

@cache
def cfac(p):
    return Counter((a,l+1) for a,l in cells(p).values())

@cache
def bfac(p):
    return Counter((0,j) for m in Counter(p).values() for j in range(1,m+1))

@cache
def pred(g,r):
    levels = tuple(Counter(g).items())
    out = []
    for ds in product(*(range(min(m,r)+1) for _,m in levels)):
        if sum(ds)==r:
            v = tuple(x for (j,m),d in zip(levels,ds)
                      for x in (j,)*(m-d)+(j-1,)*d if x)
            out.append(v)
    return tuple(out)

@cache
def pieri(g,v):
    # Vertical-strip coefficient in e_r P_v: b_g(s)/b_v(s)
    # over old cells in added columns but not in added rows.
    V = v+(0,)*(len(g)-len(v))
    rows = {i for i in range(len(g)) if g[i]!=V[i]}
    cols = {g[i]-1 for i in rows}
    out = Counter()
    for (i,j),(a,l) in cells(v).items():
        if j in cols and i not in rows:
            A,L = cells(g)[i,j]
            out[A,L+1] += 1
            out[A+1,L] -= 1
            out[a,l+1] -= 1
            out[a+1,l] += 1
    return tuple((a,b,e) for (a,b),e in out.items() if e)

def dominates(p,u):
    s=0
    for i,x in enumerate(u):
        s += (p[i] if i<len(p) else 0)-x
        if s<0: return False
    return True

shapes=[x for pp in P for x in reversed(pp)]
shapeid={x:i for i,x in enumerate(shapes)}
pairid={}
meta=[]
dege={u:max(len(w)-1 for w in E[u].values()) for u in shapes}
for p in shapes:
    A=sum(comb(x,2) for x in p)
    T=sum(i*x for i,x in enumerate(p))
    for u in reversed(P[sum(p)]):
        if dominates(p,u):
            pairid[p,u]=len(meta)
            meta.append((shapeid[p],shapeid[u],A,T+dege[u]))
assert len(meta)<2**31

ops=[]
opid={}
def intern(c):
    key=tuple(sorted((a,b,e) for (a,b),e in c.items() if e))
    if key not in opid:
        opid[key]=len(ops)
        ops.append(key)
    return opid[key]

@cache
def firstop(p,u,v):
    c=cfac(p).copy()
    old=tuple(x-1 for x in p if x>1)
    c.subtract(cfac(old))
    c.update(bfac(v))
    c.subtract(bfac(u))
    for a,b,e in pieri(u,v):
        if not a: c[a,b]+=e
    return intern(c)

def pack(*xs): return struct.pack("<"+"i"*len(xs),*xs)
nedge=wordops=0
with (work/"edges.bin").open("wb") as file:
    for p in shapes:
        n=sum(p); r=len(p)
        old=tuple(x-1 for x in p if x>1)
        secondary=[]
        if n:
            for g in reversed(P[n]):
                if old not in pred(g,r): continue
                if g==p:
                    assert not pieri(g,old)
                    continue
                assert shapeid[g]<shapeid[p]
                c=cfac(p).copy()
                c.subtract(cfac(g))
                for a,b,e in pieri(g,old): c[a,b]+=e
                secondary.append((g,intern(c)))
        for u in reversed(P[n]):
            ix=pairid.get((p,u))
            if ix is None: continue
            edges=[]
            if n:
                for v in pred(u,r):
                    src=pairid.get((old,v))
                    if src is not None:
                        edges.append((src,firstop(p,u,v),1))
                for g,op in secondary:
                    src=pairid.get((g,u))
                    if src is not None:
                        edges.append((src,op,-1))
            _,_,A,B=meta[ix]
            file.write(pack(len(edges)))
            for src,op,sign in edges:
                assert src<ix
                file.write(pack(src,op,sign))
                wordops+=(A+1)*(B+1)*(1+sum(abs(e) for a,b,e in ops[op]))
            nedge+=len(edges)
with (work/"layout.bin").open("wb") as file:
    file.write(pack(len(meta),len(ops)))
    for row in meta: file.write(pack(*row))
    for op in ops:
        file.write(pack(len(op)))
        for factor in op: file.write(pack(*factor))
with (work/"meta.pkl").open("wb") as f:
    pickle.dump((shapes,pairid,meta),f,protocol=5)
print("rows",len(shapes),"entries",len(meta),"edges",nedge,"different factored operators",len(ops))
print("disk MiB for all dense coefficient rectangles",
      sum(4*(a+1)*(b+1) for _,_,a,b in meta)//2**20,
      "upper bound billion word operations",round(wordops/1e9,2))
print("q,t ceilings",max(x[2] for x in meta),max(x[3] for x in meta),
      "seconds",round(time.monotonic()-start,2))
```
