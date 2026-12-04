```python
# Re-glue the L=2 child. For each possible pivot, delete it from the
# quintic hypergraph and optimize BOTH parents independently in that bucket.
import itertools as it, math, time
from functools import lru_cache
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

start=time.monotonic()
G,H=0x9fc020100,0xfeed36805
def slot(code,a,b,c):
    return 1-2*((code>>((a*3+b)*3+c))&1)
def F(x):
    # 0=pivot, 1=selector, 2:5 and 5:7 common, 7:9 and 9:11 private
    i=x&1
    y=x^(2047 if i else 0)
    a=((y>>2)&7).bit_count()
    b=((y>>5)&3).bit_count()
    sel=(y>>1)&1
    return (1-2*i)*slot(H if sel else G,a,b,((y>>(9 if sel else 7))&3).bit_count())
tab=[F(x) for x in range(2048)]
def mobius(v):
    a=v.copy()
    for j in range((len(a)-1).bit_length()):
        for x in range(len(a)):
            if (x>>j)&1: a[x]-=a[x^(1<<j)]
    return a
mu=mobius([(1-v)//2 for v in tab])
assert max(x.bit_count() for x,c in enumerate(mu) if c)==5
single=[Q(sum(v*(1-2*((x>>j)&1)) for x,v in enumerate(tab)),2048) for j in range(11)]
assert sum(single)==2
print("starting singletons",list(map(str,single)),flush=True)
def bucket(p):
    T={x:v for x,v in enumerate(mu) if v and x.bit_count()==5 and not (x>>p)&1}
    act=[j for j in range(11) if any((x>>j)&1 for x in T)]
    def twin(j,k):
        m=(1<<j)|(1<<k)
        return all(T.get(x^m,0)==v for x,v in T.items() if (x&m).bit_count()==1)
    groups=[]
    for j in act:
        for B in groups:
            if twin(B[0],j):
                B.append(j); break
        else: groups.append([j])
    masks=[sum(1<<j for j in B) for B in groups]
    sig={tuple((x&m).bit_count() for m in masks):v for x,v in T.items()}
    return groups,sig
@lru_cache(None)
def grid(sh): return list(it.product(*(range(s+1) for s in sh)))
@lru_cache(None)
def diff(s):
    return [(v,(-1)**(5-sum(v))*math.prod(math.comb(a,b) for a,b in zip(s,v))) for v in grid(s)]
def model(core,sig,extra):
    sh=core+extra; vv=grid(sh); ix={v:i for i,v in enumerate(vv)}
    rr=[];cc=[];dd=[];rhs=[]
    for s in vv:
        if sum(s)!=5: continue
        top=0 if any(s[len(core):]) else sig.get(s[:len(core)],0)
        for t in grid(tuple(a-b for a,b in zip(sh,s))):
            for v,c in diff(s):
                rr.append(len(rhs));cc.append(ix[tuple(a+b for a,b in zip(t,v))]);dd.append(c)
            rhs.append(top)
    n=len(vv)
    A=coo_matrix((dd,(rr,cc)),shape=(len(rhs),n)).tocsc()
    counts=np.array([math.prod(math.comb(a,b) for a,b in zip(sh,v)) for v in vv],dtype=np.int64)
    W=np.array([sum(sh)-2*sum(v) for v in vv])
    return A,np.array(rhs),counts,W
pivs=[0,1,2,5,7,9]
best={}; cases={}
for p in pivs:
    groups,sig=bucket(p)
    core=tuple(map(len,groups))
    best[p]=[2-single[p],2-single[p]+2*abs(single[p])]
    cases[p]=(core,sig)
    print("pivot",p,"top classes",groups,"top orbit count",len(sig),"start arms",
          list(map(str,best[p])),flush=True)
# Extras in opposite arms can be disjoint even if their shapes agree.
# For an arm with weight w, its objective is L(fold)+w*mean(fold).
records={}; overall=Q(2)
for extra in [(),(1,),(2,),(3,),(2,1),(4,),(2,2),(3,1),(3,2),(1,1,1)]:
    for p in sorted(pivs,key=lambda p:(-single[p],p)):
        if time.monotonic()-start>252: break
        core,sig=cases[p]; sh=core+extra
        if math.prod(k+1 for k in sh)>800: continue
        A,rhs,C,W=model(core,sig,extra)
        cons=LinearConstraint(A,rhs,rhs)
        for k,w in [(0,0),(1,2)]:
            if time.monotonic()-start>254: break
            c=C*(W+w)
            # Every strict improvement is integral in raw truth-table sums.
            den=1<<sum(sh)
            upper=(sum(map(int,c))-math.floor(best[p][k]*den)-1)//2
            cutoff=LinearConstraint(c.reshape(1,-1),-np.inf,upper)
            res=milp(c.astype(float),integrality=np.ones(len(c)),bounds=Bounds(0,1),
                     constraints=[cons,cutoff],options={'time_limit':min(4, max(0.1,254-(time.monotonic()-start))),
                                                          'mip_rel_gap':0})
            if res.x is None: continue
            b=np.rint(res.x).astype(np.int64)
            assert np.all(A@b==rhs)
            L=Q(int((C*W)@(1-2*b)),den); m=Q(int(C@(1-2*b)),den)
            val=L+w*m
            if val>best[p][k]:
                best[p][k]=val
                code=hex(sum(int(x)<<j for j,x in enumerate(b)))
                records[p,k]=(sh,code,str(L),str(m))
                total=sum(best[p])/2
                overall=max(overall,total)
                print("improved",p,"weight",w,"arm",val,"child",total,
                      "fold",records[p,k],flush=True)
print("final arm pairs",[(p,*map(str,best[p])) for p in pivs],"best child",overall,flush=True)
```
