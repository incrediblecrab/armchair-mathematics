```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr
from sympy import Matrix

# Try to certify the actual joint optimum, not just its nonpositivity.
# 104 colors of mass, demand 45 per vertex, overlap <=15 on a repaired
# edge and zero elsewhere would bound every endpoint branch by 104/15.
P,B,C = 104,45,15
S = P-2*B
E = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)

def path_range(l,flagpos):
    reach={B}
    for i in range(l):
        cap=C if i==flagpos else 0
        reach={t for r in reach
               for t in range(max(0,B-S-r-cap),min(B,B-r+cap)+1)}
    return min(reach),max(reach),len(reach)
for l in set(L):
    for j in range(-1,l):
        q=C*(j>=0)+(l//2)*S
        lo,hi=(0,min(B,q)) if l%2 else (max(0,B-q),B)
        assert path_range(l,j)==(lo,hi,hi-lo+1)

def tables(n,ee,ll):
    m=np.arange(1<<n)
    xx=np.array([((m>>i)&1) for i in range(n)])
    A=np.vstack([np.ones(len(m),dtype=int),xx])
    D=np.array([(xx[u]*xx[v])*(1 if l%2 else -1) for (u,v),l in zip(ee,ll)])
    b=np.array([P]+[B]*n)
    h=np.array([l//2*S-(0 if l%2 else B) for l in ll])
    return A,b,D,h

def exact_x(A,b,D,thresholds,x):
    ids=np.flatnonzero(x>1e-8)
    q=[Q(float(x[i])).limit_denominator(100000) for i in ids]
    def integers(q):
        den=math.lcm(*(t.denominator for t in q))
        z=[int(t*den) for t in q]
        dtype=np.int64 if max(sum(map(abs,z)),P*den)<2**60 else object
        return np.array(z,dtype=dtype),den
    def verify(q):
        z,den=integers(q)
        if min(z)<0 or not np.array_equal(A[:,ids]@z,b*int(den)
                                            if den<2**50 else b.astype(object)*den):
            return None
        return z,den
    ok=verify(q)
    if ok is None:
        # Positive basic mask masses are determined by the marginal
        # equalities and tight endpoint bounds, including zero-slack bounds.
        lhs=D[:,ids]@x[ids]
        tight=np.abs(lhs-np.rint(lhs))<1e-7
        M=np.vstack([A[:,ids],D[tight][:,ids]])
        rhs=np.r_[b,np.rint(lhs[tight]).astype(int)]
        _,R,piv=qr(M.T.astype(float),pivoting=True,mode="economic")
        take=piv[:len(ids)]
        assert len(take)==len(ids) and abs(R[len(ids)-1,len(ids)-1])>1e-9
        T=Matrix(M[take].tolist()).to_DM()
        Y=Matrix(rhs[take].tolist()).to_DM()
        num,den=T.solve_den(Y)
        q=[Q(int(v),int(den)) for v in num.to_Matrix()]
        ok=verify(q)
    assert ok is not None
    z,den=ok
    vals=D[:,ids]@z
    assert all(int(v)<=int(h)*den for v,h in zip(vals,thresholds))
    return ids,z,den,vals

# Fractional color laws on the six gadget terminals u,a,y,z,b,v.
# Checking both extreme overlaps suffices by convexity and palette symmetry.
A,b,D,h=tables(6,[(0,1),(4,5),(1,2),(1,3),(4,2),(4,3),(2,3)],[1,2,1,1,1,1,5])
pair=A[1]*A[6]
local=Counter()
for flags in it.product(range(2),repeat=7):
    head,tail,ay,az,by,bz,p=flags
    if not(p or ((ay or az) and (by or bz))): continue
    ch=bool(head or tail or ((ay or by) and (az or bz)))
    hh=h+C*np.array(flags)
    for r in (0,2*S+C*ch):
        AA=np.vstack([A,pair]); bb=np.r_[b,r]
        res=linprog(np.zeros(64),A_ub=D,b_ub=hh,A_eq=AA,b_eq=bb,method="highs")
        if res.success:
            exact_x(AA,bb,D,hh,res.x)
        local[ch,r,res.success]+=1
print("exact soft gadget endpoints (changed,overlap,feasible):",dict(local),flush=True)

adj=[[] for _ in range(12)]
for i,(u,v) in enumerate(E):
    adj[u].append((v,i)); adj[v].append((u,i))
cycles=[]
def dfs(s,u,seen,m,d):
    for v,i in adj[u]:
        nd=d+L[i]
        if nd>7: continue
        if v==s and nd==7 and m.bit_count()>=2: cycles.append(m|(1<<i))
        elif v>s and v not in seen: dfs(s,v,seen|{v},m|(1<<i),nd)
for s in range(12): dfs(s,s,{s},0)
cycles=sorted(set(cycles),key=lambda c:(c.bit_count(),c))
def bits(m):
    while m:
        t=m&-m
        yield t
        m-=t
M={0}
for j,c in enumerate(cycles):
    meet={m for m in M if m&c}
    for m in M-meet:
        for t in bits(c):
            z=m|t
            if all(any((z&cc)==v for cc in cycles[:j+1]) for v in bits(m)):
                meet.add(z)
    M=meet
assert len(M)==9386

A,b,D,h=tables(12,E,L)
rng=np.random.default_rng(3653)
pool=set()
remaining=set(M)
failed=[]
templates=0
first=None
start=time.monotonic()
while remaining and time.monotonic()-start<210:
    m=min(remaining,key=lambda n:(n.bit_count(),n))
    flags=np.array([(m>>i)&1 for i in range(30)])
    J=np.flatnonzero(flags)
    valid=np.flatnonzero(~np.any(D[(np.array(L)==1)&(flags==0)]>0,axis=0))
    small=np.array([i for i in valid if i in pool],dtype=int)
    success=False
    for ids in ([small,valid] if len(small)>15 and len(small)<len(valid) else [valid]):
        U=np.zeros((30,len(J)),dtype=int)
        U[J,np.arange(len(J))]=-C
        obj=np.r_[np.zeros(len(ids)),1+rng.random(len(J))*.1]
        res=linprog(obj,A_ub=np.hstack([D[:,ids],U]),b_ub=h,
                    A_eq=np.hstack([A[:,ids],np.zeros((len(b),len(J)))]),b_eq=b,
                    bounds=[(0,None)]*len(ids)+[(0,1)]*len(J),method="highs-ds")
        if res.status==2: continue
        assert res.success,res.message
        k,z,den,vals=exact_x(A[:,ids],b,D[:,ids],h+C*flags,res.x[:len(ids)])
        need=sum(1<<i for i,v in enumerate(vals) if int(v)>int(h[i])*den)
        assert not need&~m
        pool.update(map(int,ids[k]))
        remaining={n for n in remaining if need&~n}
        templates+=1
        if first is None: first=(need,den,list(zip(map(int,ids[k]),map(int,z))))
        success=True
        break
    if not success:
        remaining.remove(m)
        failed.append(m)
    if (templates+len(failed))%100==0:
        print("progress templates, infeasible masters, remaining:",templates,len(failed),len(remaining),flush=True)
print("core profiles with exact 104:45 soft certificate:",len(M)-len(failed)-len(remaining),
      "templates:",templates,"failed:",len(failed),"untested:",len(remaining))
print("first failed profiles:",failed[:30])
print("first exact template (needed flag mask,denominator,mask:numerator pairs):",first)
```
