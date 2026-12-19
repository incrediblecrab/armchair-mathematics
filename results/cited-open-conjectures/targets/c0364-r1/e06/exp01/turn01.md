```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="ktt8_", dir=".")).resolve()
src = r'''
from itertools import combinations, islice, accumulate, groupby
from functools import lru_cache
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ

N = 8
V = [(i,j) for j in range(9) for i in range(j+1)]
I = [p for p in V if 0 < p[0] < p[1] < 8]
R = []
for u,v in [((1,0),(1,1)), ((1,1),(0,1)), ((0,1),(-1,0))]:
    for i,j in V:
        a,b,c = (i+u[0],j+u[1]), (i+v[0],j+v[1]), (i+u[0]+v[0],j+u[1]+v[1])
        if all(p in V for p in (a,b,c)):
            R.append((V.index(a),V.index(b),V.index((i,j)),V.index(c)))
D = np.zeros((len(R),len(V)),dtype=np.int64)
for r,(a,b,c,d) in enumerate(R):
    D[r,a]=D[r,b]=1
    D[r,c]=D[r,d]=-1
ii = [V.index(p) for p in I]
A = D[:,ii].copy()
assert A.shape == (84,21)

def tableaux(l,m,n):
    if sum(l)+sum(m)!=sum(n) or any(x>y for x,y in zip(l,n)):
        return
    k=len(l)
    cells=[(i,j) for i in range(k) for j in range(n[i],l[i],-1)]
    grid=[[0]*(max(n,default=0)+2) for _ in range(k)]
    used=[0]*k
    w=[]
    def visit(t):
        if t==len(cells):
            yield tuple(w)
            return
        i,j=cells[t]
        hi=min(i+1,grid[i][j+1] or k)
        lo=1+(grid[i-1][j] if i else 0)
        for q in range(hi,lo-1,-1):
            if used[q-1]>=m[q-1] or (q>1 and used[q-2]<=used[q-1]):
                continue
            used[q-1]+=1; grid[i][j]=q; w.append(q)
            yield from visit(t+1)
            w.pop(); grid[i][j]=0; used[q-1]-=1
    yield from visit(0)

def hive(l,m,n,w):
    pos=0
    cnt=np.zeros((9,9),dtype=np.int64)
    for j,(x,y) in enumerate(zip(l,n),1):
        for q in w[pos:pos+y-x]:
            cnt[j,q]+=1
        pos+=y-x
    assert pos==len(w)
    cnt=cnt.cumsum(axis=0).cumsum(axis=1)
    L=[0,*accumulate(l)]
    h=np.array([L[j]+cnt[j,i] for i,j in V],dtype=np.int64)
    assert min(D@h)>=0
    assert [h[V.index((j,j))] for j in range(9)]==[0,*accumulate(n)]
    assert [h[V.index((j,8))]-L[8] for j in range(9)]==[0,*accumulate(m)]
    return h

@lru_cache(None)
def horns():
    rows=[]
    for k in range(1,8):
        subs=list(combinations(range(8),k))
        sh={s:tuple(reversed([x-i for i,x in enumerate(s)])) for s in subs}
        buckets={}
        for s in subs: buckets.setdefault(sum(sh[s]),[]).append(s)
        for ix,s in enumerate(subs):
            for t in subs[ix:]:
                for v in buckets.get(sum(sh[s])+sum(sh[t]),()):
                    if len(list(islice(tableaux(sh[s],sh[t],sh[v]),2)))!=1:
                        continue
                    for a,b in ([(s,t)] if s==t else [(s,t),(t,s)]):
                        row=[0]*24
                        for z in a: row[z]=1
                        for z in b: row[8+z]=1
                        for z in v: row[16+z]=-1
                        rows.append(row)
    return np.array(rows,dtype=np.int64)

def cost(p):
    return sum(k*(k-1)//2 for _,g in groupby(p) for k in [len(list(g))])

def ipray(vals):
    f=[Fraction(float(x)).limit_denominator(100000) for x in vals]
    den=lcm(*(x.denominator for x in f))
    return [int(x*den) for x in f]

def rank(M):
    if not len(M): return 0
    return DomainMatrix.from_list(M.tolist(),ZZ).rank()

@lru_cache(None)
def cone(Z):
    G=A[list(Z)]
    k=len(Z)
    if not k: return (21,21,[0]*21,[])
    # Maximize the number of tight rows opened by a single tangent vector.
    res=linprog(np.r_[np.zeros(21),-np.ones(k)],
        A_ub=np.c_[-G,np.eye(k)],b_ub=np.zeros(k),
        bounds=[(None,None)]*21+[(0,1)]*k,method="highs")
    assert res.success, res.message
    x=ipray(res.x[:21])
    y=ipray(-res.ineqlin.marginals)
    # From here on, only integer arithmetic. The dual dependence forces
    # precisely the rows not opened by x to vanish throughout the cone.
    gx=G.astype(object)@x
    assert min(gx)>=0 and min(y)>=0 and not any(np.array(y,dtype=object)@G)
    assert all((a==0)==(b>0) for a,b in zip(gx,y))
    return 21-rank(G[gx==0]),21-rank(G),x,y

def record(h,allh):
    s=D@h
    Z=tuple(map(int,np.flatnonzero(s==0)))
    dim,lin,x,y=cone(Z)
    rec=dict(h=h[ii].tolist(),Z=Z,span=dim,lineality=lin,primal=x,dual=y)
    if dim<=2 and lin<=1:
        rec["block"]="all listed rows zero"
    elif len(allh)>=4:
        us=[g[ii]-h[ii] for g in allh if not np.array_equal(g,h)][:3]
        assert len({tuple(u) for u in us})==3 and all(np.any(u) for u in us)
        t=np.maximum(0,-np.min(np.array(us)@A.T,axis=0))
        assert np.all(s>=t)
        rec.update(block="slacks dominate threshold",u=[u.tolist() for u in us],
                   t=[(int(r),int(t[r])) for r in np.flatnonzero(t)])
    else:
        rec["block"]="counterexample"
    return rec
'''
(work/"h8.py").write_text(src)
sys.path.insert(0,str(work))
from h8 import *
from collections import Counter
import ctypes.util, importlib.util, shutil, random, json, time

print("work",str(work),flush=True)
print("exact solver availability",
      {p:bool(importlib.util.find_spec(p)) for p in ("z3","islpy","pysat","ppl","ortools")},
      {p:ctypes.util.find_library(p) for p in ("z3","isl","gmp")},
      {p:shutil.which(p) for p in ("z3","cvc5","scip","normaliz")},flush=True)
H=horns()
print("proper c=1 Horn inequalities by subset size",
      sorted(Counter(map(int,H[:,:8].sum(axis=1))).items()),flush=True)
seed=((2,2,1,1,0,0,0,0),(3,2,2,1,1,1,0,0),(4,3,3,2,1,1,1,1))
sw=list(tableaux(*seed))
assert len(sw)==4
assert all(min(D@hive(*seed,w))>=0 for w in sw)

rng=random.Random(813024)
masks={}
for mask in range(128):
    p=tuple(sum((mask>>q)&1 for q in range(j,7)) for j in range(8))
    if cost(p)<=9: masks.setdefault(cost(p),[]).append(mask)
profiles=[(a,b,13-a-b) for a in masks for b in masks if 13-a-b in masks]
def partition(c):
    mask=rng.choice(masks[c])
    gaps=[rng.choice((1,1,2,3)) if mask>>q&1 else 0 for q in range(7)]
    return tuple(sum(gaps[j:]) for j in range(8))

stats=Counter(); clipped=Counter(); examples=[]; tested=set(); iterations=0
start=time.monotonic()
with (work/"cost13-initial.jsonl").open("x") as out:
    while len(tested)<64 and iterations<600000 and time.monotonic()-start<180:
        iterations+=1
        l,m,p=map(partition,rng.choice(profiles))
        off,rem=divmod(sum(l)+sum(m)-sum(p),8)
        if rem or off<0: continue
        n=tuple(v+off for v in p)
        B=l,m,n
        if B in tested or min(H@np.array(l+m+n))<1: continue
        tested.add(B)
        ws=list(islice(tableaux(*B),4))
        clipped[len(ws)]+=1
        hs=[hive(*B,w) for w in ws]
        rr=[record(h,hs) for h in hs] if len(hs)>=3 else []
        data=dict(boundary=B,costs=list(map(cost,B)),words=ws,anchors=rr)
        out.write(json.dumps(data,separators=(",",":"))+"\n"); out.flush()
        for rec in rr:
            stats[rec["span"],rec["lineality"],rec["block"]]+=1
        if rr and not examples:
            examples.append((B,list(map(cost,B)),ws,rr[0]["h"],rr[0].get("u"),rr[0].get("t")))
        if any(rec["block"]=="counterexample" for rec in rr):
            print("CANDIDATE",data,flush=True)
            break
print("draws, distinct Horn-strict cost-13 boundaries, counts clipped at four:",
      iterations,len(tested),sorted(clipped.items()))
print("exact (span,lineality,block type):",sorted(stats.items()))
print("first boundary, costs, words, anchor interiors, displacements, sparse threshold:",examples)
```
