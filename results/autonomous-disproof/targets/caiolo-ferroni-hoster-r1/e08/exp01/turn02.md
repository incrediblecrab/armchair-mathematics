```python
from pathlib import Path
import sys
work = Path("/tmp/fiveblock_f4vk3hr_")
sys.path.insert(0, str(work))
from five import *
from time import monotonic

def direct(p,d,u,n):
    F=profile(p,d,u)
    assert all(F[a]+F[b]>=F[a|b]+F[a&b] for a in range(32) for b in range(32))
    assert all(F[a]<=F[a|1<<i] for a in range(32) for i in range(5))
    outside=[[i for i in range(5) if not j>>i&1] for j in range(32)]
    flat=[]
    for s in product(*(range(ni+1) for ni in n)):
        costs=[b+sum(s[i] for i in I) for b,I in zip(F,outside)]
        h=min(costs)
        missing=sum(1<<i for i in range(5) if s[i]<n[i])
        if not any(j&missing and v==h for j,v in enumerate(costs)):
            flat.append((h,s))
    flat.sort(reverse=True)
    r=F[-1]
    P=[]
    for h,s in flat:
        k=r-h
        v=[0]*k+[(-1)**k]
        group=[[0]*(k+1) for j in range(k+1)]
        for (hh,t),q in zip(flat,P):
            if hh>h and all(a<=b for a,b in zip(s,t)):
                w=prod(comb(ni-a,b-a) for ni,a,b in zip(n,s,t))
                z=group[hh-h]
                for i,b in enumerate(q):
                    z[i]+=w*b
        for j in range(1,k+1):
            z=group[j]
            for i,b in enumerate(z):
                if b:
                    for l in range(j+1):
                        v[i+l]-=(-1)**j*b
        if k:
            assert v.pop()==0
        P.append(v)
    return len(flat),tuple(P[-1])

for d in (5,3):
    u=(1,0,0,0)
    r,cap,rows=size_basis(1,d,u)
    for ex in [(0,)*5,(1,0,2,1,6)]:
        n=tuple(a+b for a,b in zip(cap,ex))
        types,h=direct(1,d,u,n)
        g=at_sizes(rows,ex)
        assert h==Hcoef(r,g)
        print("DIRECT",d,n,types,"G",g,flush=True)

runner=r'''
from five import *
from itertools import combinations
from time import monotonic

def comps(s):
    for a,b,c in combinations(range(s+3),3):
        yield (a,b-a-1,c-b-1,s+2-c)

def canonical(d,u):
    return d!=3 or (u[0]<=u[1] and u[2]<=u[3])

def initialgrid():
    return [(2**max(k,0),2**max(-k,0)) for k in range(-23,7)]

def pilot(p,r):
    s=r-8*p
    a,b=divmod(s,4)
    us={tuple(a+(i<b) for i in range(4)),(s,0,0,0),(0,0,s,0)}
    grid=initialgrid()
    consensus=None
    start=monotonic()
    num=0
    for d in (5,3):
        for u in sorted(us):
            rr,cap,rows=size_basis(p,d,u)
            assert rr==r
            first=rows[(0,)*5]
            assert min(first[0],first[-1])>0
            assert all(min(g[0],g[-1])>=0 for g in rows.values())
            signs=signgrid(rows,grid)
            consensus=signs if consensus is None else [x if x==y else 0 for x,y in zip(consensus,signs)]
            num+=1
    print("PILOT",p,r,num,"sec",round(monotonic()-start,2),"usable",
          [(k-23,z) for k,z in enumerate(consensus) if z and (z!=1 or k>3)],
          "sep",separators(consensus,grid,(r-1)//2),flush=True)
'''
(work/"runner.py").write_text(runner)
exec(compile(runner,str(work/"runner.py"),"exec"))
for r in range(8,19):
    pilot(1,r)
for r in (16,17,18):
    pilot(2,r)
```
