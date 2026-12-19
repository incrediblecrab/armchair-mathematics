```python
from math import comb
from fractions import Fraction
from functools import cache
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Test arbitrary unions of up to three witness classes, not just three
# particular generators. An odd self-witness always gives an even one:
# moving one step toward the split lowers its odd excess by at most one.
start = monotonic()
P = 2470802868028531
rows = [(X,Y) for X in range(21,31) for Y in range(11)]

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

assert sum(C(30,X)*C(32,Y) for X,Y in rows)==P

@cache
def hist(n,k,s,h):
    return tuple(C(k,j)*C(n-k,s-j) if j>=h else 0 for j in range(k+1))

@cache
def couple(n,k,s,t,h):
    # A conditional uniform t-set contains a coupled conditional uniform
    # s-set. Verify that the quantile coupling of their cut counts lies
    # between J_s and J_s+t-s, then nest within both parts of the arm.
    assert s<=t
    a,b=hist(n,k,s,h),hist(n,k,t,h)
    A,B=sum(a),sum(b)
    assert A and B
    for j in range(k+1):
        assert sum(a[:max(0,j+1-t+s)])*B <= sum(b[:j+1])*A <= sum(a[:j+1])*B

def vol(side,k,h,a,b):
    if side==0:
        return sum(hist(30,k,a,h))*C(32,b)
    return C(30,a)*sum(hist(32,k,b,h))

def model(r,d,side,k):
    x=max(21,r-10)-d
    y=r-x
    a,b=30-x,y
    h=k//2+d
    if not (0<=a<=30 and 0<=b<=32) or not vol(side,k,h,a,b):
        return
    layers=[]
    for z in range(d):
        if min(a,b)<z:
            continue
        M=vol(side,k,h-z,a-z,b-z)
        assert M
        K=[]
        for X,Y in rows:
            t=max(42-x-X,y+Y-20)
            if t<=z:
                K.append(0)
            else:
                couple((30,32)[side],k,(a-z,b-z)[side],(X,32-Y)[side],h-z)
                K.append(vol(side,k,h-z,X,32-Y))
        layers.append((M,tuple(K)))
    if len(layers)==1:
        m,k0=layers[0]
        q=Fraction(m,sum(k0))
    else:
        (m,k0),(n,k1)=layers
        rays={(1,0),(0,1)} | {(b0,a0) for a0,b0 in zip(k0,k1) if a0 and b0}
        q=max(Fraction(i*m+j*n,sum(max(i*l,j*v) for l,v in zip(k0,k1)))
              for i,j in rays)
    return q,tuple(layers)

models={}
for r in range(63):
    for d in (1,2):
        for s,n in enumerate((30,32)):
            for k in range(2,n+1,2):
                g=(r,d,s,k)
                m=model(*g)
                if m is not None:
                    models[g]=m

order=sorted(models,key=lambda g:(-models[g][0],g))
q=[models[g][0] for g in order]
n=len(q)
print("even-cut witness classes",n,"per-class add/delete bounds, ten largest",
      [(order[i],str(q[i])) for i in range(10)],flush=True)
print("largest sum for two distinct classes",q[0]+q[1],flush=True)

# For each outsider layer i let gamma_i be the fraction of conditional
# paths in the union of its class's cones. Additions <= sum M_i gamma_i.
# A product row j loses >= max_i K_ij gamma_i. A feasible allocation
# of its unit budget among i, paying K_ij per unit, certifies the bound.
@cache
def certificate(layers):
    M,K=zip(*layers)
    p=len(M)
    D=np.array(K,dtype=float)/np.array(M,dtype=float)[:,None]
    I,J=np.nonzero(D)
    used, jj=np.unique(J,return_inverse=True)
    ne=len(I)
    A=np.zeros((p+len(used),ne+1))
    A[:p,-1]=1.
    A[I,np.arange(ne)]=-D[I,J]
    A[p+jj,np.arange(ne)]=1.
    c=np.zeros(ne+1)
    c[-1]=-1.
    sol=linprog(c,A_ub=A,b_ub=[0]*p+[1]*len(used),bounds=(0,None),method="highs")
    assert sol.success
    den=10**10
    alloc=[max(0,round(float(x)*den)) for x in sol.x[:-1]]
    byrow=[[] for j in used]
    for e,j in enumerate(jj):
        byrow[j].append(e)
    for es in byrow:
        excess=sum(alloc[e] for e in es)-den
        if excess>0:
            e=max(es,key=alloc.__getitem__)
            alloc[e]-=excess
        assert min(alloc[e] for e in es)>=0 and sum(alloc[e] for e in es)<=den
    paid=[0]*p
    for f,i,j in zip(alloc,I,J):
        paid[i]+=f*K[i][j]
    lower=min(Fraction(a,den*m) for a,m in zip(paid,M))

    # Obtain an independently feasible exact primal ray too. upper<1
    # means this relaxation genuinely cannot exclude a positive gain.
    v=[max(0,round(-float(t)*den)) for t in sol.ineqlin.marginals[:p]]
    assert sum(v)>0
    num=sum(max(Fraction(v[i]*K[i][j],M[i]) for i in range(p)) for j in used)
    upper=num/sum(v)
    assert lower<=upper
    return lower, upper

def hard_tuples(size):
    def rec(prefix,i,need,partial):
        if need==0:
            yield prefix
            return
        for j in range(i,n-need+1):
            if partial+sum(q[j:j+need])<=1:
                break
            yield from rec(prefix+(j,),j+1,need-1,partial+q[j])
    yield from rec((),0,size,Fraction(0))

def known(gs):
    # Independently certified complete rank cases from turns 8-9.
    rs={g[0] for g in gs}
    return ((len(rs)==1 and 29<=min(rs)<=33)
            or (rs<={31,32} and all(g[1]==1 for g in gs)))

for size,budget in [(3,155),(4,243)]:
    cnt=Counter()
    unresolved=[]
    worst=None
    finished=True
    for t in hard_tuples(size):
        if monotonic()-start>budget:
            finished=False
            break
        gs=tuple(order[i] for i in t)
        cnt["sum>1"]+=1
        if known(gs):
            cnt["already covered by rank certificate"]+=1
            continue
        layers=tuple(sorted(lay for g in gs for lay in models[g][1]))
        lo,hi=certificate(layers)
        if lo>=1:
            cnt["joint payment certified"]+=1
        else:
            cnt["proved relaxation insufficient" if hi<1 else "rounding inconclusive"]+=1
            if len(unresolved)<8:
                unresolved.append((gs,str(lo),str(hi)))
        if worst is None or lo<worst[0]:
            worst=(lo,gs)
    print("class count",size,"total distinct selections",comb(n,size),
          "exhausted",finished,"counts",dict(cnt),
          "certified by marginal sum",comb(n,size)-cnt["sum>1"] if finished else "not tallied",
          "worst joint payment",None if worst is None else (str(worst[0]),worst[1]),
          "first unresolved",unresolved,"elapsed",round(monotonic()-start,1),flush=True)
    if not finished:
        break
```
