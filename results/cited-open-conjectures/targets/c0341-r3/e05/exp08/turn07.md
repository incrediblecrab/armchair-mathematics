```python
import itertools as it
import math, time
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr
from sympy import Matrix

start=time.monotonic()
E=sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
L=(2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
special=(5,17,25)
exception=(42644804,42652996,42685764)
F0={tuple(sorted(e)) for e in [(0,7),(1,6),(2,8),(3,6),(3,40),(4,44),
     (7,52),(21,61),(45,66),(56,57),(58,70),(4,48)]}
n=12; paths=[]; pieces=[]
for (u,v),l in zip(E,L):
    paths.append([u]+list(range(n,n+l-1))+[v]); n+=l-1
for i,path in enumerate(paths):
    ee=list(zip(path,path[1:]))
    if i in special:
        u,a,y,b,t,v=path; z=n; n+=5
        p=[y,z+1,z+2,z+3,z+4,z]
        ee=[(u,a),(b,t),(t,v),(a,y),(a,z),(b,y),(b,z)]+list(zip(p,p[1:]))
    vv=[path[0],path[-1]]+sorted({t for e in ee for t in e}-set(E[i]))
    pieces.append((vv,ee,[(vv.index(u),vv.index(v)) for u,v in ee]))
assert n==75

def matrix(n):
    m=np.arange(1<<n)
    return np.vstack([np.ones(len(m),dtype=int),np.array([(m>>j)&1 for j in range(n)])])

def certified(a,b,d,h,x):
    ids=np.flatnonzero(x>1e-8)
    a,d=a[:,ids],d[:,ids]
    def verify(z,den):
        den=int(den); z=list(map(int,z))
        if den<0: den=-den; z=[-j for j in z]
        if den==0 or min(z)<0: return None
        dt=np.int64 if max(sum(z),200*den)<2**60 else object
        z=np.array(z,dtype=dt)
        if all(int(s)==int(t)*den for s,t in zip(a@z,b)) and all(
                int(s)<=int(t)*den for s,t in zip(d@z,h)):
            return ids,z,den
    vv=[Q(float(x[j])).limit_denominator(100000) for j in ids]
    den=math.lcm(*(t.denominator for t in vv))
    ans=verify([int(t*den) for t in vv],den)
    if ans is not None: return ans
    tight=np.abs(d@x[ids]-h)<1e-7
    M=np.vstack([a,d[tight]]); y=np.r_[b,h[tight]]
    _,R,piv=qr(M.T.astype(float),mode="economic",pivoting=True)
    t=len(ids); j=piv[:t]
    assert len(j)==t and abs(R[t-1,t-1])>1e-9
    N,den=Matrix(M[j].tolist()).to_DM().solve_den(Matrix(y[j].tolist()).to_DM())
    ans=verify(N.to_Matrix(),den)
    assert ans is not None
    return ans

@lru_cache(None)
def localmat(i,flags):
    vv,_,ee=pieces[i]
    X=matrix(len(vv))
    DD=np.array([X[u+1]*X[v+1] for u,v in ee])
    valid=np.ones(X.shape[1],dtype=bool)
    for j in range(len(ee)):
        if not (flags>>j)&1: valid &= DD[j]==0
    return X[:,valid],DD[[j for j in range(len(ee)) if flags>>j&1]][:,valid]

@lru_cache(None)
def interval(i,P,margins,flags=0,cap=0):
    X,D=localmat(i,flags); pair=X[1]*X[2]
    h=np.full(D.shape[0],cap,dtype=int); b=np.array([P,*margins])
    out=[]
    for sign in (1,-1):
        r=linprog(sign*pair,A_eq=X,b_eq=b,A_ub=D if len(h) else None,
                  b_ub=h if len(h) else None,method="highs-ds")
        if not r.success:
            assert r.status==2
            return None
        k,z,den=certified(X,b,D,h,r.x)
        out.append(Q(int(pair[k]@z),den))
    return (math.ceil(out[0]),math.floor(out[1]))

Xcore=matrix(12)
Dcore=np.array([Xcore[u+1]*Xcore[v+1] for u,v in E])
def corecert(P,b,ranges):
    b=tuple(b)
    if any(r is None or r[0]>r[1] for r in ranges): return None
    valid=np.ones(Xcore.shape[1],dtype=bool)
    for j,t in enumerate(b):
        if not t: valid &= Xcore[j+1]==0
    ds=[]; hs=[]
    for i,((lo,hi),(u,v)) in enumerate(zip(ranges,E)):
        if hi<min(b[u],b[v]):
            if hi==0: valid &= Dcore[i]==0
            else: ds.append(Dcore[i]); hs.append(hi)
        if lo>0:
            if lo==b[u]: valid &= Xcore[u+1]<=Xcore[v+1]
            elif lo==b[v]: valid &= Xcore[v+1]<=Xcore[u+1]
            else: ds.append(-Dcore[i]); hs.append(-lo)
    if not valid.any(): return None
    X=Xcore[:,valid]; D=np.array(ds,dtype=int).reshape(-1,Xcore.shape[1])[:,valid]
    h=np.array(hs,dtype=int); bb=np.array([P,*b])
    r=linprog(np.zeros(X.shape[1]),A_eq=X,b_eq=bb,A_ub=D if len(h) else None,
              b_ub=h if len(h) else None,method="highs-ds")
    if not r.success:
        assert r.status==2
        return None
    k,z,den=certified(X,bb,D,h,r.x)
    return den,list(zip(map(int,np.flatnonzero(valid)[k]),map(int,z)))

for label,P,B,F in [('old seed',37,15,set()),('selected repair',51,22,F0)]:
    ranges=[]
    for i,(vv,ee,_) in enumerate(pieces):
        flags=sum(1<<j for j,e in enumerate(ee) if tuple(sorted(e)) in F)
        ranges.append(interval(i,P,(B,)*len(vv),flags,P-2*B))
    sol=corecert(P,[B]*12,ranges)
    print(label,"exact coloring at",Q(P,B),bool(sol),"terminal law",sol,flush=True)

# For the three exceptional profiles replace soft-edge bounds by explicit
# endpoint-charge disjunctions. A fixed endpoint loses 15 units of demand
# per charge. An unfixed soft edge will lose at most 15 by deleting its
# overlap at whichever endpoint is later charged.
@lru_cache(None)
def options(i,flag):
    vv,ee,loc=pieces[i]; ne=len(ee)
    if i not in special:
        clauses=[set(range(ne))] if flag else []
    else:
        clauses=[{3,4,*range(7,12)},{5,6,*range(7,12)}]
        if flag: clauses += [{0,1,2,3,5},{0,1,2,4,6}]
    ret=set()
    for sz in range(len(clauses)+1):
        for f in it.combinations(range(ne),sz):
            F=set(f)
            if not all(F&row for row in clauses): continue
            if not all(any(F&row=={j} for row in clauses) for j in F): continue
            for pick in it.product(*(loc[j] for j in f)):
                ret.add(tuple(sorted(pick)))
    keep=set()
    for key in sorted(ret,key=lambda k:(len(k),k)):
        if not any(t in keep for j in range(len(key)) for t in it.combinations(key,j)):
            keep.add(key)
    return tuple(sorted(keep))

def partition(opts):
    d={}
    for k in opts: d.setdefault((k.count(0),k.count(1)),[]).append(k)
    return [tuple(o) for o in d.values()]

def run(m,limit):
    flags=[(m>>i)&1 for i in range(30)]
    groups=[options(i,f) for i,f in enumerate(flags)]
    active=[i for i in range(30) if groups[i]!=((),)]
    order=sorted(active,key=lambda i:(0 if L[i]==1 else 1 if i in special else 2,L[i],i))
    counts=Counter(); unresolved=[]
    def visit(fixed):
        if time.monotonic()>limit: raise TimeoutError
        counts["nodes"]+=1
        b=[45]*12
        for i,opts in fixed.items():
            u,v=E[i]; b[u]-=15*opts[0].count(0); b[v]-=15*opts[0].count(1)
        b=[max(0,t) for t in b]
        rr=[]; parts={}
        for i,((u,v),l,f) in enumerate(zip(E,L,flags)):
            if i in fixed:
                vals={}
                for k in fixed[i]:
                    marg=(b[u],b[v])+tuple(max(0,45-15*k.count(j)) for j in range(2,len(pieces[i][0])))
                    r=interval(i,104,marg)
                    if r is None: r=(1,0)
                    vals.setdefault(r,[]).append(k)
                lo=max(z[0] for z in vals); hi=min(z[1] for z in vals)
                if (lo,hi) not in vals: parts[i]=[tuple(o) for o in vals.values()]
            elif l%2:
                lo=0; hi=(26 if i in special else 14*(l//2))+15*f
            else:
                lo=max(0,b[u]+b[v]-45-14*(l//2)-15*f); hi=min(b[u],b[v])
            rr.append((lo,min(hi,b[u],b[v])))
        if corecert(104,b,rr) is not None:
            counts["certified leaves"]+=1
            return
        i=next((i for i in order if i not in fixed),None)
        if i is not None:
            classes=partition(groups[i])
        elif parts:
            i=min(parts,key=lambda j:len(parts[j])); classes=parts[i]
        else:
            counts["unresolved leaves"]+=1
            if len(unresolved)<2: unresolved.append((b,rr))
            return
        for k in classes: visit({**fixed,i:k})
    complete=True
    try: visit({})
    except TimeoutError: complete=False
    print("profile",m,"finished",complete,"branch counts",dict(counts),
          "sample unresolved projected bounds",unresolved[:1],flush=True)

for j,m in enumerate(exception):
    now=time.monotonic()
    run(m,now+max(1,(start+255-now)/(3-j)))
```
