```python
import itertools as it
import math, time
from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver
from scipy.optimize import linprog

# Price survivors selected by the unrestricted dual, rather than taking the
# first extension of a witness. Each dual gives a rigorous affine upper
# bound on T across *all* profiles. Smaller T means larger chi_f.
start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
u,v=np.array(E).T
B=(np.arange(4096)[:,None]>>np.arange(12))&1
D=B[:,u]^B[:,v]
S=1-2*B
V=np.r_[D.T,(1-D).T]
def cycles(path,induced):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b:
            yield tuple(sorted(ix[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])))
        if induced: return
    if not induced and len(path)==5: return
    for z in G[b]:
        if z>a and z not in path and (not induced or all(z not in G[j] for j in path[1:-1])):
            yield from cycles(path+[z],induced)
C=[c for a in G for c in cycles([a],True)]
pent=[c for a in G for c in cycles([a],False) if len(c)==5]
s=Solver(name="cadical195"); s.add_clause([1]); top=1
def new():
    global top
    top+=1
    return top
def add(*ls):
    a=set(map(int,ls))
    if 1 not in a:
        a.discard(-1)
        s.add_clause(sorted(a))
q=[[new() for j in range(3)] for e in E]
for a,b,c in q: add(a,-b); add(b,-c)
units=[c for a,b,c in q]
for lits,k in ((units,8),([-a for a in units],25)):
    cn=CardEnc.atmost(lits,k,top_id=top,encoding=1)
    top=cn.nv; s.append_formula(cn.clauses)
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
for c in C:
    for k in range(1,len(c)+1,2):
        for f0 in it.combinations(c,k):
            f=set(f0); base=2*len(c)-k
            ts=tuple(-i-1 if i in f else i+1 for i in c)
            add(-le(ts,(7-base)//2))
            lits.append([le(ts,(L-base)//2) for L in (9,11,15)])
            rows.append([int(i+1 in ts)-int(-i-1 in ts) for i in range(30)])
R=np.array(rows); neg=(R<0).sum(axis=1); l9,l11,l15=np.array(lits).T
for i in range(30):
    add(-q[i][0],q[i][2],*l9[R[:,i]!=0])
for i,j in it.combinations(range(30),2):
    for sg in (-1,1):
        a=abs(R[:,i]+sg*R[:,j])
        add(-q[i][0],q[i][2],-q[j][0],q[j][2],*l9[a==1],*l11[a==2])
for d in D[:2048]:
    k=neg+R@d
    add(*(units[i] for i in np.flatnonzero(d==0)),*l11[k==3],*l15[k==5])

def fix(i,p):
    return ([q[i][p-2]] if p>1 else [])+([-q[i][p-1]] if p<4 else [])
pat=[]
for c in pent:
    for ex in [*it.combinations(c,1),*it.combinations(c,2)]:
        w=tuple((i,4 if i not in ex else 2 if len(ex)==1 else 3) for i in c)
        z=new(); ps=[a for i,p in w for a in fix(i,p)]
        for a in ps: add(-z,a)
        add(z,*[-a for a in ps]); pat.append(z)
assert len(pat)==1080
add(*pat)
def ints(xx):
    z=[F(float(x)).limit_denominator(10**6) for x in xx]
    g=math.lcm(*(x.denominator for x in z))
    return g,np.array([int(a*g) for a in z],dtype=object)
def price(p):
    rhs=np.r_[2*p,9-2*p]
    r=linprog(-np.ones(4096),A_ub=V,b_ub=rhs,A_eq=S.T,b_eq=np.ones(12),method="highs")
    assert r.success
    ids=np.flatnonzero(r.x>1e-9); den,x=ints(r.x[ids])
    assert min(x)>=0 and all(S[ids].T@x==den) and all(V[:,ids]@x<=rhs*den)
    g,y=ints(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(S@y[:12]+V.T@y[12:])>=g
    T=F(int(sum(x)),den)
    assert T==F(int(sum(y[:12])+rhs@y[12:]),g)
    return T,g,y,[(int(i),int(a)) for i,a in zip(ids,x)],den
def expanded(p,y):
    rhs=np.r_[2*p,9-2*p]; w=y[12:]; a=2*y[:12].copy()
    for i,(b,c) in enumerate(E):
        a[b]+=w[i]+w[30+i]; a[c]+=w[i]+w[30+i]
    a=np.maximum(a,0); w=2*w
    div=math.gcd(*(int(z) for z in np.r_[a,w]))
    a=a//div; w=w//div
    ends=B[:,u]+B[:,v]; valid=np.all(ends[:,p==4]<2,axis=1)
    W=int(sum(a)+(rhs-1)@w)
    m=np.flatnonzero(valid)
    ind=B[m]@a+((rhs-np.c_[ends[m],ends[m]])//2)@w
    j=int(np.argmax(ind))
    return W,int(ind[j]),int(m[j]),list(map(int,a)),[(i,int(z)) for i,z in enumerate(w) if z]

def bounder(g,y):
    c=list(map(int,2*(y[12:42]-y[42:])))
    base=int(sum(y[:12])+9*sum(y[42:])+sum(c)+3*sum(min(x,0) for x in c))
    terms=sorted([(abs(a),l if a>0 else -l) for i,a in enumerate(c) if a for l in q[i]],reverse=True)
    suffix=[0]*(len(terms)+1)
    for i in reversed(range(len(terms))): suffix[i]=suffix[i+1]+terms[i][0]
    @lru_cache(None)
    def lim(i,b):
        if b<0: return -1
        if b>=suffix[i]: return 1
        w,l=terms[i]; f=lim(i+1,b); t=lim(i+1,b-w)
        if f==t: return f
        z=new()
        add(-z,l,f); add(-z,-l,t); add(z,l,-f); add(z,-l,-t)
        return z
    # Strict bound T_dual < a/b; constants and threshold comparisons are integral.
    return lambda r:lim(0,(r.numerator*g-1)//r.denominator-base)
def model():
    m=set(s.get_model())
    p=np.array([1+sum(x in m for x in h) for h in q])
    L=2*(R@p)+9*neg
    assert min(L)>=9 and 5<=sum(p==4)<=8
    for d in D[:2048][np.all(D[:2048,p==4],axis=1)]:
        assert min(2*(R@(p-d))+7*neg)<7
    assert any(sum(9-2*p[i] for i in c)==9 for c in pent)
    return p

seeds=[
 "123421144244123221424442324443","332111344344331323434123411142",
 "224314123331412223123331414444","334313122331411222114121414444",
 "243414212433342134212332333333","143422433344232211333231312233",
 "444422131231131334333221233133","421414211343132413422114221341",
 "411411321311214324413114341114","441134133412313121432421114124"]
queue=deque(seeds)
visited=set(); newprofs=set(); hist=Counter(); outcomes=Counter(); best=F(100)
bestdata=None
# Keep the original feasible region intact even if several seed directions
# select the same profile. A temporary gate requests a few distinct ties.
while queue and len(visited)<180 and time.monotonic()-start<225:
    key=queue.popleft()
    if key in visited: continue
    visited.add(key)
    p=np.array(list(map(int,key)))
    T,g,y,pr,den=price(p)
    less=bounder(g,y); gate=new()
    for th in [F(7),F(15,2),F(23,3),F(8),F(8)+F(1,10**5)]:
        lim=less(th)
        s.conf_budget(3000)
        ans=s.solve_limited(assumptions=[gate,lim])
        outcomes[str(th),"SAT" if ans else "UNSAT" if ans is False else "budget"]+=1
        if not ans: continue
        for tie in range(3):
            p1=model(); k1="".join(map(str,p1))
            pred=F(int(sum(y[:12])+np.r_[2*p1,9-2*p1]@y[12:]),g)
            assert pred<th
            if k1 not in newprofs:
                newprofs.add(k1)
                t1,g1,y1,pr1,d1=price(p1)
                assert t1<=pred
                hist[str(2*t1/(t1-1))]+=1
                if k1 not in visited: queue.append(k1)
                if t1<best:
                    best=t1
                    cert=expanded(p1,y1)
                    assert F(cert[0],cert[1])==2*t1/(t1-1)
                    bestdata=(k1,str(t1),cert,d1,pr1)
                    print("new strongest survivor (p,T,(W,A,argmax,terminal weights,indexed path weights),den,mask masses)",bestdata,flush=True)
            add(-gate,*[-a for i,pv in enumerate(p1) for a in fix(i,int(pv))])
            if tie==2 or time.monotonic()-start>225: break
            s.conf_budget(1500)
            if not s.solve_limited(assumptions=[gate,lim]): break
        break
    add(-gate)
    if best<7: break
print("distinct dual source profiles",len(visited),"new pentagon survivors",len(newprofs),
      "exact chi histogram",dict(hist),"first-query statuses per strict threshold",dict(outcomes),
      "seconds",round(time.monotonic()-start,1),flush=True)
```
