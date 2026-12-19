```python
import itertools as it
import math
import time
from fractions import Fraction
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr
from sympy import Matrix

P,B,C=104,45,15
S=P-2*B
E=sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
L=(2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
special=(5,17,25)
start=time.monotonic()

def tables(n,ee,ll):
    m=np.arange(1<<n)
    X=np.array([(m>>i)&1 for i in range(n)])
    A=np.vstack([np.ones(len(m),dtype=int),X])
    D=np.array([X[u]*X[v]*(1 if l%2 else -1) for (u,v),l in zip(ee,ll)])
    b=np.array([P]+[B]*n)
    h=np.array([l//2*S-(0 if l%2 else B) for l in ll])
    return A,b,D,h

def exact(A,b,D,h,x):
    ids=np.flatnonzero(x>1e-8)
    a,d=A[:,ids],D[:,ids]
    def check(z,den):
        z=list(map(int,z)); den=int(den)
        if den<0: z=[-t for t in z]; den=-den
        if not z or min(z)<0 or not den: return None
        dt=np.int64 if max(sum(z),den*200)<2**60 else object
        z=np.array(z,dtype=dt)
        vals=d@z
        if (all(int(v)==int(t)*den for v,t in zip(a@z,b)) and
            all(int(v)<=int(t)*den for v,t in zip(vals,h))):
            return ids,z,den,vals
    q=[Fraction(float(x[i])).limit_denominator(100000) for i in ids]
    den=math.lcm(*(t.denominator for t in q))
    result=check([int(t*den) for t in q],den)
    if result is not None: return result
    tight=np.abs(d@x[ids]-h)<1e-7
    M=np.vstack([a,d[tight]])
    y=np.r_[b,h[tight]]
    _,R,piv=qr(M.T.astype(float),mode="economic",pivoting=True)
    t=len(ids)
    if len(piv)<t or min(R.shape)<t or abs(R[t-1,t-1])<1e-9: return None
    j=piv[:t]
    N,den=Matrix(M[j].tolist()).to_DM().solve_den(Matrix(y[j].tolist()).to_DM())
    return check(N.to_Matrix(),den)

def feasible(A,b,D,h):
    res=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=b,A_ub=D,b_ub=h,method="highs-ds")
    if res.status==2: return None
    assert res.success,res.message
    ans=exact(A,b,D,h,res.x)
    assert ans is not None,"failed to reconstruct feasible basic point"
    return ans

# Compute guaranteed integral endpoint overlap ranges separately for
# each locally admissible flag pattern. Only feasible extremes are used.
A,b,D,h=tables(6,[(0,1),(4,5),(1,2),(1,3),(4,2),(4,3),(2,3)],[1,2,1,1,1,1,5])
AA=np.vstack([A,A[1]*A[6]])
local=Counter()
badflags=[]
for f in it.product(range(2),repeat=7):
    head,tail,ay,az,by,bz,p=f
    if not(p or ((ay or az) and (by or bz))): continue
    ch=int(head or tail or ((ay or by) and (az or bz)))
    hh=h+C*np.array(f)
    assert feasible(AA,np.r_[b,0],D,hh) is not None
    for r in range(2*S+C*ch,-1,-1):
        if feasible(AA,np.r_[b,r],D,hh) is not None: break
    local[ch,r]+=1
    if r<2*S+C*ch: badflags.append((f,r))
cap=[min(r for (j,r) in local if j==i) for i in range(2)]
print("local certified ranges [0,r] by (changed,r):",dict(local),
      "worst caps:",cap,"exceptional flags:",badflags,flush=True)

adj=[[] for _ in range(12)]
for i,(u,v) in enumerate(E):
    adj[u].append((v,i)); adj[v].append((u,i))
cycles=set()
def dfs(s,u,seen,m,length):
    for v,i in adj[u]:
        nd=length+L[i]
        if nd>7: continue
        if v==s and nd==7 and m.bit_count()>=2: cycles.add(m|1<<i)
        elif v>s and v not in seen: dfs(s,v,seen|{v},m|1<<i,nd)
for s in range(12): dfs(s,s,{s},0,0)
cycles=sorted(cycles,key=lambda c:(c.bit_count(),c))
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
delta=np.full(30,C,dtype=int)
for i in special: h[i]=cap[0]; delta[i]=cap[1]-cap[0]
order=sorted(M,key=lambda m:(m.bit_count(),m))
remaining=set(M)
failed=[]
templates=0
pool=set()
first=None
rng=np.random.default_rng(3653)
for m in order:
    if m not in remaining: continue
    if time.monotonic()-start>245: break
    f=np.array([(m>>i)&1 for i in range(30)])
    J=np.flatnonzero(f)
    V=np.flatnonzero(~np.any(D[(np.array(L)==1)&(f==0)]>0,axis=0))
    small=np.array([i for i in V if i in pool],dtype=int)
    success=False
    for ids in ([small,V] if 15<len(small)<len(V) else [V]):
        U=np.zeros((30,len(J)),dtype=int)
        U[J,np.arange(len(J))]=-delta[J]
        res=linprog(np.r_[np.zeros(len(ids)),1+.1*rng.random(len(J))],
                    A_eq=np.hstack([A[:,ids],np.zeros((len(b),len(J)))]),b_eq=b,
                    A_ub=np.hstack([D[:,ids],U]),b_ub=h,
                    bounds=[(0,None)]*len(ids)+[(0,1)]*len(J),method="highs-ds")
        if res.status==2: continue
        assert res.success,res.message
        x=res.x[:len(ids)]
        approx=(D[:,ids]@x>h+1e-7).astype(int)
        assert not np.any(approx>f)
        ans=exact(A[:,ids],b,D[:,ids],h+delta*approx,x)
        if ans is None:
            ans=feasible(A[:,ids],b,D[:,ids],h+delta*approx)
        assert ans is not None
        k,z,den,vals=ans
        need=sum(1<<i for i,v in enumerate(vals) if int(v)>int(h[i])*den)
        assert need&~m==0
        pool.update(map(int,ids[k]))
        remaining={n for n in remaining if need&~n}
        if first is None: first=(need,den,list(zip(map(int,ids[k]),map(int,z))))
        templates+=1
        success=True
        break
    if not success:
        remaining.remove(m)
        failed.append(m)
    if (templates+len(failed))%150==0:
        print("templates, LP-infeasible, untested:",templates,len(failed),len(remaining),flush=True)
print("exact soft coverage / total:",len(M)-len(failed)-len(remaining),len(M),
      "templates:",templates,"uncovered LP-infeasible:",len(failed),
      "untested:",len(remaining),"seconds:",round(time.monotonic()-start,1))
print("first uncovered:",failed[:30])
print("sample exact template (required flag mask,den,mask:numerator pairs):",first)
```
