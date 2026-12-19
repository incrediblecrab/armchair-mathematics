```python
import itertools as it
import math, time
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
u,v=np.array(E).T
B=(np.arange(4096)[:,None]>>np.arange(12))&1
S=1-2*B
D=B[:,u]^B[:,v]
def cycles(path,induced,host=None):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b:
            yield tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1]))
        if induced: return
    if len(path)>=10: return
    for z in G[b]:
        if z<=a or z in path or (induced and any(z in G[j] for j in path[1:-1])): continue
        if host is not None and sum(ix[tuple(sorted(e))] not in host for e in zip(path,path[1:]+[z]))>2:
            continue
        yield from cycles(path+[z],induced,host)
holes=[c for a in range(12) for c in cycles([a],True)]

def integers(a):
    f=[F(float(z)).limit_denominator(10**6) for z in a]
    h=math.lcm(*(z.denominator for z in f))
    return h,np.array([int(h*z) for z in f],dtype=object)
@lru_cache(40)
def columns(U):
    ids=np.flatnonzero(np.all(B[:,u[list(U)]]*B[:,v[list(U)]]==0,axis=1))
    return ids,np.r_[D[ids].T,(1-D[ids]).T]
def price(p):
    rhs=np.r_[2*p,9-2*p]
    ids,V=columns(tuple(np.flatnonzero(p==4)))
    r=linprog(-np.ones(len(ids)),A_ub=V,b_ub=rhs,A_eq=S[ids].T,b_eq=np.ones(12),method="highs")
    assert r.success
    pos=np.flatnonzero(r.x>1e-9); den,x=integers(r.x[pos])
    assert min(x)>=0 and all(S[ids[pos]].T@x==den) and all(V[:,pos]@x<=rhs*den)
    g,y=integers(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(S[ids]@y[:12]+V.T@y[12:])>=g
    T=F(int(sum(x)),den)
    assert T==F(int(sum(y[:12])+rhs@y[12:]),g)
    return 2*T/(T-1),y
def expanded(p,y):
    rhs=np.r_[2*p,9-2*p]; a=2*y[:12].copy(); w=y[12:]
    for i,(b,c) in enumerate(E):
        for j in (b,c): a[j]+=w[i]+w[30+i]
    a=np.maximum(a,0); w=2*w
    div=math.gcd(*(int(z) for z in np.r_[a,w]))
    a=a//div; w=w//div
    ids,V=columns(tuple(np.flatnonzero(p==4)))
    ends=B[ids][:,u]+B[ids][:,v]
    W=int(sum(a)+(rhs-1)@w)
    weights=B[ids]@a+((rhs-np.c_[ends,ends])//2)@w
    A=int(max(weights))
    return W,A,ids[weights==A],list(map(int,a)),[(i,int(z)) for i,z in enumerate(w) if z]

record=np.array(list(map(int,"432434111134112233132212414344")))
chi,y=price(record)
W,alpha,tight,a,w=expanded(record,y)
assert F(W,alpha)==chi==F(23,10)
pent=next(c for x in G for c in cycles([x],False) if len(c)==5 and sum(9-2*record[i] for i in c)==9)
print("exact record: fatal pentagon edges and odd lengths",pent,[int(9-2*record[i]) for i in pent],
      "terminal weights",a,"indexed nonzero path weights",w,"W,A,argmax",W,alpha,int(tight[0]),flush=True)
# At equality every color must maximize the expanded independent weight.
# Look for a palette at the optimum's lowest possible denominator.
Q=np.r_[np.ones((1,len(tight)),dtype=int),B[tight].T,D[tight].T]
lo=np.r_[23,np.full(12,10),23-3*(9-2*record)]
hi=np.r_[23,np.full(12,10),6*record]
r=milp(np.zeros(len(tight)),integrality=np.ones(len(tight)),bounds=Bounds(0,23),
       constraints=LinearConstraint(Q,lo,hi),options={"time_limit":12})
if r.x is not None:
    x=np.rint(r.x).astype(int)
    assert min(x)>=0 and np.all(lo<=Q@x) and np.all(Q@x<=hi)
    print("verified (23:10) terminal masks, repeated by multiplicity:",
          np.repeat(tight,x).tolist(),flush=True)
else:
    print("minimal denominator search:",r.message,flush=True)

# Start from the 12-unit 30/13 profile, keeping its nonunit labels fixed
# initially. Allow arbitrary thinning/relabeling of its unit edges to give
# 5--8 remaining units; then admit one or two off-skeleton changes.
seed=np.array(list(map(int,"123421144244123221424442324443")))
host=set(np.flatnonzero(seed==4))
s=Solver(name="cadical195"); s.add_clause([1]); top=1
def new():
    global top
    top+=1
    return top
def add(*ls):
    z=set(map(int,ls))
    if 1 not in z: s.add_clause(sorted(z-{-1}))
q=[[new() for j in range(3)] for e in E]
for i,(a,b,c) in enumerate(q):
    add(a,-b); add(b,-c)
    if i not in host: add(-c)
def fix(i,k):
    return ([q[i][k-2]] if k>1 else [])+([-q[i][k-1]] if k<4 else [])
def conjunction(ls):
    z=new()
    for l in ls: add(-z,l)
    add(z,*[-l for l in ls])
    return z
def atmost(ls,k,gate=1):
    global top
    cn=CardEnc.atmost(ls,k,top_id=top,encoding=1)
    top=max(top,cn.nv)
    for c in cn.clauses: add(-gate,*c)
unit=[q[i][2] for i in sorted(host)]
atmost(unit,8); atmost([-l for l in unit],len(host)-5)
@lru_cache(None)
def le(ts,r):
    if r<0: return -1
    if r>=3*len(ts): return 1
    if len(ts)==1:
        t=ts[0]
        return -q[t-1][r] if t>0 else q[-1-t][2-r]
    m=len(ts)//2; a,b=ts[:m],ts[m:]; z=new()
    for k in range(max(0,r+1-3*len(b)),min(3*len(a),r+1)+1):
        add(-z,le(a,k-1),le(b,r-k))
    for k in range(max(0,r-3*len(b)),min(3*len(a),r)+1):
        add(z,-le(a,k),-le(b,r-k))
    return z
rows=[]; lits=[]
for c in holes:
    for k in range(1,len(c)+1,2):
        for f in it.combinations(c,k):
            ts=tuple(-i-1 if i in f else i+1 for i in sorted(c))
            base=2*len(c)-k
            add(-le(ts,(7-base)//2))
            lits.append([le(ts,(L-base)//2) for L in (9,11,15)])
            rows.append([int(i+1 in ts)-int(-i-1 in ts) for i in range(30)])
R=np.array(rows); neg=(R<0).sum(axis=1); l9,l11,l15=np.array(lits).T
for i in range(30): add(-q[i][0],q[i][2],*l9[R[:,i]!=0])
for i,j in it.combinations(range(30),2):
    for sg in (-1,1):
        z=abs(R[:,i]+sg*R[:,j])
        add(-q[i][0],q[i][2],-q[j][0],q[j][2],*l9[z==1],*l11[z==2])
for d in D[:2048]:
    h=neg+R@d
    add(*(q[i][2] for i in host if not d[i]),*l11[h==3],*l15[h==5])
patterns=set()
for a in G:
    for c in cycles([a],False,host):
        if len(c)<5: continue
        for n in (1,2):
            for ex in it.combinations(c,n):
                others=set(c)-set(ex)
                if len(others)>8 or not others<=host: continue
                choices=((1,0,2),(3,1,2),(2,0,4),(2,1,4)) if n==1 else ((1,0,2),(3,1,2))
                for ps in it.product(choices,repeat=n):
                    odd=len(others)+sum(j for i,j,z in ps)
                    L=odd+sum(z for i,j,z in ps)
                    if odd%2 and L>=9:
                        patterns.add(tuple(sorted([(i,4) for i in others]+[(i,t[0]) for i,t in zip(ex,ps)])))
add(*(conjunction([l for i,x in w0 for l in fix(i,x)]) for w0 in sorted(patterns)))
change=[-conjunction(fix(i,int(seed[i]))) for i in range(30) if i not in host]
print("12-unit thinning family: fatal signed cycle patterns",len(patterns),flush=True)
best=F(0)
for k in range(3):
    gate=new(); atmost(change,k,gate)
    hist=Counter(); complete=False
    while time.monotonic()-start<246:
        if not s.solve(assumptions=[gate]):
            complete=True; break
        m=set(s.get_model())
        p=np.array([1+sum(l in m for l in z) for z in q])
        assert min(2*(R@p)+9*neg)>=9 and 5<=sum(p==4)<=8
        assert sum(p[i]!=seed[i] for i in range(30) if i not in host)==k
        assert all(min(2*(R@(p-d))+7*neg)<7 for d in D[:2048][np.all(D[:2048,p==4],axis=1)])
        chi,y=price(p); hist[str(chi)]+=1
        if chi>best:
            W,alpha,tight,a,w=expanded(p,y)
            assert F(W,alpha)==chi
            best=chi
            print("thinning record",k,"".join(map(str,p)),str(chi),"W,A,argmax",W,alpha,int(tight[0]),
                  "terminal and path weights",a,w,flush=True)
        add(*[-l for i,x in enumerate(p) for l in fix(i,int(x))])
        if chi>F(7,3): break
    print("off-skeleton changes",k,"complete",complete,"priced",sum(hist.values()),
          "exact unrestricted optima",dict(hist),"seconds",round(time.monotonic()-start,1),flush=True)
    add(-gate)
    if not complete: break
```
