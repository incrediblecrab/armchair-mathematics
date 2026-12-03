```python
from itertools import product
from math import comb, prod, lcm, isqrt
from fractions import Fraction as F
from collections import Counter
import tempfile
import numpy as np

def rot(p): return p[1:]+p[:1]
states=list(product(range(4),range(3)))
pts=[p for p in product(states,repeat=3) if p==min(p,rot(p),rot(rot(p)))]
def size(p): return (1 if p==rot(p) else 3)*prod(comb(3,a)*comb(2,b) for a,b in p)
layers={(j,k):[] for j in range(10) for k in range(7)}
for p in pts: layers[tuple(map(sum,zip(*p)))].append(size(p))
possible={}
for jk,ws in layers.items():
    bits=1
    for w in ws:bits|=bits<<w
    possible[jk]=[i for i in range(sum(ws)+1) if bits>>i&1]
def edges(n,choices):
    xs=sorted(range(n+1),key=lambda j:len(choices[j]))[:6]
    cols=[]
    for j in range(n+1):
        cs=[F(comb(n,j),comb(n,a))*prod(F(j-b,a-b) for b in xs if b!=a) for a in xs]
        d=lcm(*(c.denominator for c in cs))
        cols.append((d,[int(c*d) for c in cs],set(choices[j])))
    out=[]
    for v in product(*(choices[a] for a in xs)):
        row=[]
        for d,c,S in cols:
            t=sum(a*b for a,b in zip(c,v))
            if t%d or t//d not in S:break
            row.append(t//d)
        else:out.append(row)
    return out
J,K=np.indices((10,7))
cj=np.array([comb(9,j) for j in range(10)])
ck=np.array([comb(6,k) for k in range(7)])
vol=cj[:,None]*ck[None,:]
L=lcm(*map(int,cj),*map(int,ck))
D=54*L
U=np.array(edges(9,[possible[j,0] for j in range(10)]))*L//cj
V=np.array(edges(6,[possible[0,k] for k in range(7)]))*L//ck
ok=np.zeros((10,7,vol.max()+1),dtype=bool)
for (j,k),vs in possible.items():ok[j,k,vs]=True
# The four corner-adjacent interior cells have orbit volumes summing to 54.
inter=np.array(list(product(possible[1,1],possible[8,1],possible[1,5])))*D//54
den=1120*D
factor=J*(9-J)*K*(6-K)
aff=np.array([28-4*(J-1)-7*(K-1),4*(J-1),7*(K-1)])*factor
def kras(n,a,j):
    return sum((-1)**i*comb(j,i)*comb(n-j,a-i) for i in range(max(0,a+j-n),min(a,j)+1))
sh=sorted((s for s in layers if sum(s)<=5),key=lambda s:(sum(s),s))
T=np.array([[kras(9,a,j)*kras(6,b,k) for a,b in sh] for j,k in layers])
# Least possible exact Parseval cost for each signed coefficient total, shape by shape.
cost=[]
for s in sh:
    dp={0:0}
    for w in layers[s]:
        new={}
        for v,e in dp.items():
            B=isqrt((256-e)//w)
            for k in range(-B,B+1):
                u=v+w*k; t=e+w*k*k
                if t<new.get(u,257):new[u]=t
        dp=new
    cost.append(dp)
stats=Counter()
records=[]
for lo,hi in product(U,repeat=2):
    if np.diff(lo-hi,n=5)[0]:continue
    for l,r in product(V,repeat=2):
        if (lo[0],hi[0],lo[-1],hi[-1])!=(l[0],l[-1],r[0],r[-1]):continue
        if np.diff(l-r,n=5)[0]:continue
        stats["edges"]+=1
        base=(9*((6-K)*lo[:,None]+K*hi[:,None])
              +6*((9-J)*l[None,:]+J*r[None,:])
              -((9-J)*((6-K)*lo[0]+K*hi[0])+J*((6-K)*lo[-1]+K*hi[-1])))
        delta=inter-base[[1,8,1],[1,1,5]]
        nums=(1120*base+(delta@aff.reshape(3,-1)).reshape(-1,10,7))*vol
        mask=np.all((nums>=0)&(nums<=vol*den)&(nums%den==0),axis=(1,2))
        ns=nums[mask]//den
        ns=ns[np.all(ok[J,K,ns],axis=(1,2))]
        stats["integral_orbit_layers"]+=len(ns)
        for n in ns:
            raw=(vol-2*n).ravel()@T
            if np.any(raw%2048):continue
            ts=raw//2048
            if min(ts[:3])<0:continue
            stats["aligned_integral"]+=1
            es=sum(c.get(v,257) for c,v in zip(cost,ts))
            if es>256:continue
            stats["parseval"]+=1
            # A single supported shape already gives an upper bound if it covers all contributors.
            coeff=[int(ts[0]),int(ts[2]),int(ts[1])]
            rows=[((1-(a+b)%2),a,b) for (a,b),t in zip(sh,ts) if t]
            if any(all(not c or v for c,v in zip(coeff,row)) and
                   sum(F(c*c,v) for c,v in zip(coeff,row) if c)<=256 for row in rows):continue
            stats["after_one_row"]+=1
            records.append(tuple(map(int,ts)))
print("counts:",stats)
sets=Counter((r[0],r[2]//9,r[1]//6) for r in records)
print("remaining singleton triples (# profiles):",sets.most_common(100))
f=tempfile.NamedTemporaryFile(prefix="ghcp16_screen_",suffix=".npz",delete=False)
np.savez_compressed(f,records=np.array(records,dtype=np.int64).reshape(-1,21),sh=sh)
f.close()
print("records path",f.name)
```
