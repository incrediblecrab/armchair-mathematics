```python
from itertools import product
from math import comb, prod, lcm
from fractions import Fraction as Q
from collections import Counter, defaultdict
import numpy as np
import sympy as sp

cells=list(product(range(10),range(7)))
def vol(p): return comb(9,p[0])*comb(6,p[1])
choices={p:1 for p in cells}
control={p:0 for p in cells}
for t in product(list(product(range(4),range(3))),repeat=3):
    R={t,t[1:]+t[:1],t[2:]+t[:2]}
    if t!=min(R):continue
    p=tuple(map(sum,zip(*t)))
    w=len(R)*prod(comb(3,a)*comb(2,b) for a,b in t)
    choices[p]|=choices[p]<<w
    if any(t[i][0]==3 and t[(i+1)%3][0] in (1,2) for i in range(3)):
        control[p]+=w
opts={p:tuple(i for i in range(vol(p)+1) if choices[p]>>i&1) for p in cells}

# Independent interpolation: no boundary blending or residual-polynomial formula.
# At each choice of 21 nodes, invert the exact total-degree-five evaluation matrix.
xx=[0,9,1,8,2,7]; yy=[0,6,1,5,2,4]
mons=[(a,b) for a in range(6) for b in range(6-a)]
nodes=[(xx[a],yy[b]) for a,b in mons]
def ev(ps):
    return sp.Matrix([[vol((x,y))*x**a*y**b for a,b in mons] for x,y in ps])
interp=ev(cells)*ev(nodes).inv()
den=int(sp.ilcm(*(v.q for v in interp)))
mat=np.array(interp*den,dtype=np.int64)
assert max(sum(abs(int(a))*vol(p) for a,p in zip(row,nodes)) for row in mat)<2**62

def edge(axis):
    n=[9,6][axis]
    ps=[(j,0) if axis==0 else (0,j) for j in range(n+1)]
    ids=sorted(range(n+1),key=lambda j:len(opts[ps[j]]))[:6]
    V=sp.Matrix([[vol(p)*j**d for d in range(6)] for j,p in enumerate(ps)])
    L=V*V[ids,:].inv()
    D=int(sp.ilcm(*(v.q for v in L)))
    As=np.array(L*D,dtype=np.int64)
    ret=[]
    for q in product(*(opts[ps[j]] for j in ids)):
        v=As@q
        if np.any(v%D):continue
        v=tuple(map(int,v//D))
        if all(z in opts[p] for z,p in zip(v,ps)):ret.append(v)
    return ret
ux,uy=edge(0),edge(1)
bd=[p for p in nodes if p[0] in (0,9) or p[1] in (0,6)]
inter=[p for p in nodes if p not in bd]
bound=set()
for a,b in product(ux,repeat=2):
    for c in uy:
        if (a[0],b[0])!=(c[0],c[6]):continue
        for d in uy:
            if (a[9],b[9])!=(d[0],d[6]):continue
            def entry(x,y):
                if y==0:return a[x]
                if y==6:return b[x]
                return (c if x==0 else d)[y]
            bound.add(tuple(entry(*p) for p in bd))
known=np.array(sorted(bound),dtype=np.int64)
free=np.array(list(product(*(opts[p] for p in inter))),dtype=np.int64)
fixed=known@mat[:,[nodes.index(p) for p in bd]].T
delta=free@mat[:,[nodes.index(p) for p in inter]].T
volume=np.array(list(map(vol,cells)))
allowed=np.zeros((70,max(volume)+1),dtype=bool)
for i,p in enumerate(cells):allowed[i,opts[p]]=True
profiles=[]
for row in delta:
    v=fixed+row
    v=v[np.all((v%den==0)&(v>=0)&(v<=den*volume),axis=1)]//den
    profiles.extend(v[np.all(allowed[np.arange(70),v],axis=1)])
assert len(profiles)==len({tuple(p) for p in profiles})
ctl=np.array([control[p] for p in cells])
assert any(np.array_equal(ctl,v) for v in profiles)
def K(n,a,j):
    return sum((-1)**i*comb(j,i)*comb(n-j,a-i) for i in range(max(0,a+j-n),min(a,j)+1))
sh=sorted(mons,key=lambda p:(sum(p),p))
T=np.array([[K(9,a,j)*K(6,b,k) for a,b in sh] for j,k in cells])
certs=defaultdict(list)
excluded=[]
for v in profiles:
    raw=(volume-2*v)@T
    # Use fractions throughout; impose neither Parseval nor coefficient granularity.
    co=tuple(Q(int(raw[i]),2048) for i in (0,2,1))
    if min(co)<0:continue
    rows=[(1-(a+b)%2,a,b) for (a,b),t in zip(sh,raw) if t!=0]
    bounds=[(sum((c*c/h for c,h in zip(co,r) if c),Q(0))/256,r) for r in rows
            if all(not c or h for c,h in zip(co,r))]
    if not bounds or min(bounds)[0]>1:excluded.append((co,rows))
    else:certs[co].append(min(bounds))
print("interpolation denominator, independent boundary vectors, interior vectors, profiles:",
      den,len(fixed),len(delta),len(profiles))
print("control totals /2048:",((volume-2*ctl)@T)[[0,2,1]]//2048)
print("aligned totals (16 times center, triple sum, pair sum), # profiles, worst best-row squared bound and rows:")
for co,gs in sorted(certs.items()):
    print(tuple(map(str,co)),len(gs),str(max(gs)[0]),sorted(set(r for _,r in gs)))
print("uncertified",excluded)
```
