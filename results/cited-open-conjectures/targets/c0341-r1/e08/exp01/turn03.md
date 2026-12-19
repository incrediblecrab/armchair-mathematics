```python
from pathlib import Path
src = r'''
import itertools as it, time, hashlib
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def eid(u,v): return ix[tuple(sorted((u,v)))]
perms=sorted({tuple(eid(g[u],g[v]) for u,v in E)
              for g in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()})
assert len(perms)==120
cy={3:set(),4:set(),5:set()}
def dfs(p):
    if len(p)>=3 and p[1]<p[-1] and G.has_edge(p[-1],p[0]):
        cy[len(p)].add(tuple(sorted(eid(a,b) for a,b in zip(p,p[1:]+p[:1]))))
    if len(p)<5:
        for v in G[p[-1]]:
            if v>p[0] and v not in p: dfs(p+[v])
for u in G: dfs([u])
assert [len(cy[k]) for k in (3,4,5)]==[20,30,72]
def mask(t): return sum(1<<i for i in t)
through=[[] for _ in E]
for t in cy[3]|cy[5]:
    for i in t: through[i].append(mask(t))
def orbit_levels():
    # Keep the numerically largest unit mask in each orbit. Removing its
    # lowest set bit leaves a canonical mask: an image beating that parent
    # already beats it above the removed bit, hence would beat the child.
    lut=np.zeros((120,3,1024),dtype=np.uint32)
    for h,p in enumerate(perms):
        for j in range(3):
            for i in range(10):
                n=1<<i
                lut[h,j,n:2*n]=lut[h,j,:n]|(1<<p[10*j+i])
    identity=tuple(range(30)); order=[h for h,p in enumerate(perms) if p!=identity]
    levels=[np.array([0],np.uint32)]
    for k in range(1,31):
        chunks=[]
        for i in range(30):
            old=levels[-1]
            v=old[(old&((2<<i)-1))==0]|(1<<i)
            for m in through[i]:
                v=v[(v&m)!=m]
            if not len(v): continue
            for h in order:
                w=lut[h,0,v&1023]|lut[h,1,(v>>10)&1023]|lut[h,2,v>>20]
                v=v[w<=v]
                if not len(v): break
            if len(v): chunks.append(v)
        if not chunks: break
        levels.append(np.sort(np.concatenate(chunks)))
    return levels

P=[(1<<i)|(1<<j) for i,j in it.combinations(range(5),2)]
def z(v,k): return 1+10*v+k
def unit(i): return 121+i
def meet(i): return 151+i
def diff(i): return 181+i
cnf=[[z(0,0)]]
for v in G:
    cnf.append([z(v,k) for k in range(10)])
    cnf.extend([[-z(v,j),-z(v,k)] for j,k in it.combinations(range(10),2)])
for i,(u,v) in enumerate(E):
    for j,k in it.product(range(10),repeat=2):
        t=(P[j]&P[k]).bit_count()
        cnf.append([-(meet(i) if t==0 else unit(i)),-z(u,j),-z(v,k)])
        if t==2: cnf.append([-diff(i),-z(u,j),-z(v,k)])
col=Solver(name="g4",bootstrap_with=cnf)

tri=[(mask(t),t) for t in sorted(cy[3])]
quad=[(mask(t),t) for t in sorted(cy[4])]
FULL=(1<<30)-1
def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def domain(U):
    A=D=0; conflicts=[]
    for m,t in tri:
        s=(U&m).bit_count()
        if s==2: A|=m&~U
        elif s==1: conflicts.append(m&~U)
        else: assert s==0
    for m,t in quad:
        if (U&m).bit_count()==3: D|=m&~U
    for m in conflicts:
        if m&A:
            assert (m&A).bit_count()==1
            D|=m&~A
    assert not (A&D)
    return A,D,[tuple(bits(m)) for m in conflicts if not m&(A|D)]
def cols(U,A,D):
    conditions=[unit(i) for i in bits(U)]+[meet(i) for i in bits(A)]+[diff(i) for i in bits(D)]
    if not col.solve(assumptions=conditions): return None
    mdl=set(col.get_model())
    b=tuple(P[next(k for k in range(10) if z(v,k) in mdl)] for v in range(12))
    t=[(b[u]&b[v]).bit_count() for u,v in E]
    assert all(t[i]==0 for i in bits(U)) and all(t[i]>=1 for i in bits(A)) and all(t[i]<=1 for i in bits(D))
    return b,t

def verify_mask(U):
    A,D,conf=domain(U); F=FULL&~(A|D|U)
    # A and D are forced to x=2 and x=4, respectively. All other
    # restrictions on F are negative pairs. Try one box for this entire U.
    ans=cols(U,A|F,D|F)
    if ans is not None: return 1,None
    with Solver(name="g4",bootstrap_with=[[-i-1,-j-1] for i,j in conf]) as local:
        boxes=0
        while local.solve():
            m=set(local.get_model() or [])
            Q=sum(1<<i for i in bits(F) if i+1 in m)
            # Favor broad boxes, allowing only one kind of exception first.
            for X,Y in ((A|Q,D|F),(A|F,D|(F^Q)),(A|Q,D|(F^Q))):
                ans=cols(U,X,Y)
                if ans is not None: break
            if ans is None:
                xs=tuple(6 if U>>i&1 else 2 if (A|Q)>>i&1 else 4 for i in range(30))
                return boxes,xs
            _,t=ans
            cl=[i+1 if t[i]==0 else -i-1 for i in bits(F) if t[i]!=1]
            assert all((h>0)!=bool(Q>>(abs(h)-1)&1) for h in cl)
            local.add_clause(cl); boxes+=1
        return boxes,None
'''
Path("ico7_masks.py").write_text(src)
exec(compile(src,"ico7_masks.py","exec"))
start=time.monotonic()
levels=orbit_levels()
print("canonical unit-mask counts",list(map(len,levels)),"total",sum(map(len,levels)),
      "enumeration seconds",round(time.monotonic()-start,2),flush=True)
flat=np.concatenate(levels)
np.save("ico7_masks.npy",flat)
print("canonical mask digest (popcount then numeric, little-endian uint32)",
      hashlib.sha256(flat.astype("<u4").tobytes()).hexdigest(),flush=True)
# Test dense masks first, where a unit edge forces endpoint disjointness.
start=time.monotonic(); failures=[]; completed=0
for k in reversed(range(len(levels))):
    hist=Counter()
    for u in levels[k]:
        n,x=verify_mask(int(u))
        if x is not None:
            failures.append(x); print("INTEGRAL FAILURE",int(u),x,flush=True); break
        hist[n]+=1; completed+=1
        if time.monotonic()-start>160: break
    print("unit count",k,"certified masks",sum(hist.values()),"out of",len(levels[k]),
          "single-box",hist[1],"boxes",sum(n*c for n,c in hist.items()),
          "max boxes",max(hist,default=0),flush=True)
    if failures or time.monotonic()-start>160: break
print("total certified",completed,"seconds",round(time.monotonic()-start,2),flush=True)
```
