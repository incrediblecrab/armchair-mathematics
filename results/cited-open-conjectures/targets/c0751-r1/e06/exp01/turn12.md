```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def A(k):
    return ([(3*i-1,-1) for i in range(-k,k+2)]
            + [(2*i-1,0) for i in range(-3*k-2,3*k+4) if i!=1]
            + [(3*i+1,1) for i in range(-k-1,k+1)] + [(-1,2)])

X,Z=A(1),A(5)
S=[(x,y,z) for x,y in X for z,Y in Z if y==Y]
P=np.array(S,dtype=np.int64)
N=len(S)
clock=monotonic()
cnf=[]
nv=N
def var():
    global nv
    nv+=1
    return nv
def cl(*v): cnf.append(v)
for ax,B in ((0,X),(2,Z)):
    for p in B: cl(*(i for i,s in enumerate(S,1) if (s[ax],s[1])==p))

# Attempt an independent exclusion with no diagonal catalogs: retain
# only low-complexity secant losses and rare triangle-normal identities.
J,K=np.triu_indices(N,1)
data={}
dropped=set()
for i in range(N-2):
    k=int(np.searchsorted(J,i+1))
    a,b,c=np.cross(P[J[k:]]-P[i],P[K[k:]]-P[i]).T
    ix=np.flatnonzero((a!=0)&(c!=0))
    a,b,c=a[ix],b[ix],c[ix]
    g=np.gcd(np.gcd(abs(a),abs(b)),abs(c))*np.sign(a)
    a,b,c=a//g,b//g,c//g
    assert np.all((abs(b)<4096)&(abs(c)<128))
    h=(a*8192+b+4096)*256+c+128
    perm=np.argsort(h)
    vv,starts,cc=np.unique(h[perm],return_index=True,return_counts=True)
    for key,at,num in zip(vv.tolist(),starts.tolist(),cc.tolist()):
        if key in dropped: continue
        ts=data.setdefault(key,[])
        if len(ts)+num>2:
            del data[key]; dropped.add(key); continue
        for t in perm[at:at+num]:
            j=int(k+ix[t])
            ts.append((i+1,int(J[j])+1,int(K[j])+1))
print("rare mixed triangle normals",sorted(Counter(map(len,data.values())).items()),flush=True)
for ts in data.values():
    if len(ts)==1: cl(*(-i for i in ts[0]))
    else:
        for a,b in (ts,ts[::-1]):
            for v in set(b)-set(a): cl(*(-i for i in a),v)
del data,dropped

lines=defaultdict(lambda:defaultdict(set))
for (i,p),(j,q) in combinations(enumerate(S,1),2):
    a,b,c=(q[h]-p[h] for h in range(3))
    g=gcd(gcd(a,b),c)
    if (a,b,c)<(0,0,0): g=-g
    a,b,c=a//g,b//g,c//g
    x,y,z=p
    line=(a*y-b*x,a*z-c*x) if a else ((x,b*z-c*y) if b else (x,y))
    lines[a,b,c][line].update((i,j))
hist=Counter()
stages=defaultdict(list)
for d,ls in lines.items():
    pairs=sum(len(v)*(len(v)-1)//2 for v in ls.values())
    hist[pairs]+=1
    stages[next(h for h in (2,4,8,16,40,120,100000) if h>=pairs)].append((d,ls))
print("small secant multiplicities",sorted(hist.items())[:12],flush=True)

ors={}
def OR(vs):
    k=tuple(sorted(vs))
    if len(k)==1: return k[0]
    if k not in ors:
        r=ors[k]=var()
        cl(-r,*k)
        for v in k: cl(r,-v)
    return ors[k]
def AND(a,b): return -OR((-a,-b))
def even(v):
    v=list(v)
    if not v: return
    a=v[0]
    for b in v[1:-1]:
        t=var()
        cl(a,b,-t); cl(-a,-b,-t); cl(a,-b,t); cl(-a,b,t)
        a=t
    if len(v)==1: cl(-a)
    else: cl(-a,v[-1]); cl(a,-v[-1])
even(range(1,N+1))
sol=Solver(name="cadical195")
nd=0
for h,extra in sorted(stages.items()):
    for d,ls in extra:
        terms=[]
        for vs in ls.values():
            v=sorted(vs)
            terms.extend(AND(OR(v[:j]),v[j]) for j in range(1,len(v)))
        even(terms)
    nd+=len(extra)
    sol.append_formula(cnf); cnf.clear()
    sol.conf_budget(18000 if h<40 else 30000)
    ans=sol.solve_limited()
    print("chord cutoff",h,"direction equations",nd,"result",ans,
          "vars",nv,"seconds",round(monotonic()-clock,2),flush=True)
    if ans is False or monotonic()-clock>205: break
sol.delete()
```
