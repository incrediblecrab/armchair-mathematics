```python
# Standalone: no paths or modules from earlier sandbox runs.
from itertools import combinations, permutations, product
from math import comb
from fractions import Fraction
from collections import Counter
import time, shutil
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
start=time.monotonic()
E=255
pt=[1<<i for i in range(8)]
L=[sum(z) for z in combinations(pt,2)]
pairs=[pt[i]|pt[i+4] for i in range(4)]
X=pairs[0]|pairs[2]
sub=lambda s,t:s&t==s
nm=lambda s:''.join(str(i+1) for i in range(8) if s>>i&1)
Q=[s|t for s,t in combinations(pairs,2) if s|t!=X]
H=sorted(Q+[sum(z) for z in combinations(pt,3) if not any(sub(sum(z),q) for q in Q)])
pen={l:[h for h in H if sub(l,h)] for l in L}
ins={h:[l for l in L if sub(l,h)] for h in H}
G=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for f in product(range(2),repeat=4):
        image=[1<<(pi[i%4]+4*((i//4)^f[i%4])) for i in range(8)]
        G.append([sum(image[i] for i in range(8) if s>>i&1) for s in range(256)])
def reps(S,g):
    S=set(S)
    while S:
        s=min(S)
        yield s
        S-={p[s] for p in g}
def build(B,u,T):
    # All rows are upper bounds or equalities with integer coefficients.
    rows=[[],[]]; cols=[[],[]]; vals=[[],[]]; rhs=[[],[]]
    lo=[];hi=[];integ=[];vcoef={};pcoef={}
    def var(a=0,b=1,k=0):
        i=len(lo);lo.append(a);hi.append(b);integ.append(k);return i
    def row(terms,n,eq=False):
        k=int(eq); r=len(rhs[k]);rhs[k].append(n)
        for i,v in terms:
            if v:rows[k].append(r);cols[k].append(i);vals[k].append(v)
    def hot(domain):
        dom=list(domain); d={j:var(int(len(dom)==1),1,1) for j in dom}
        row([(i,1) for i in d.values()],1,True)
        return d
    y={l:hot([u] if l==B else range(1+(6-u if any(sub(l,h) for h in pen[B]) else 3))) for l in L}
    z={h:hot([6] if h==T else range(u if sub(B,h) else 0,7)) for h in H}
    def ht(d,sgn=1):return [(i,sgn*j) for j,i in d.items() if j]
    for h in H:
        for t,i in z[h].items():
            vcoef[i]=-t**3;pcoef[i]=-comb(t,3)
    jt={}
    for l in L:
        k=len(pen[l])
        for h in pen[l]:
            q={}
            for j,i in y[l].items():
                room=12-j-sum(max(0,min(z[g])-j) for g in pen[l] if g!=h)
                for t in z[h]:
                    if 0<=t-j<=room:q[j,t]=var()
                row([(v,1) for (a,t),v in q.items() if a==j]+[(i,-1)],0,True)
            for t,i in z[h].items():
                row([(v,1) for (a,s),v in q.items() if s==t]+[(i,-1)],0,True)
            jt[l,h]=q
        for j,i in y[l].items():
            # Perspective equality: delta split by the selected b_L.
            d=var(0,12-j)
            terms=[(v,t-j) for h in pen[l] for (a,t),v in jt[l,h].items() if a==j and t>j]
            row(terms+[(d,1),(i,j-12)],0,True)
            for div in range(2,7):
                cuts=[(v,t//div) for v,t in terms if t>=div]
                if cuts:row(cuts+[(i,-((12-j)//div))],0)
            vcoef[i]=(k-1)*j**3;vcoef[d]=-3*j*j
            pcoef[i]=comb(j,2)+(k-1)*comb(j,3);pcoef[d]=-comb(j,2)
    for h in H:
        packs=[[l for l in ins[h] if l&p] for p in pt if p&h]
        packs += [[l,f] for l,f in combinations(ins[h],2) if not l&f]
        for t,i in z[h].items():
            for pack in packs:
                for div in (1,2,3):
                    cuts=[(v,j//div) for l in pack for (j,s),v in jt[l,h].items() if s==t and j>=div]
                    if cuts:row(cuts+[(i,-(t//div))],0)
            # All distinct lines in H have pairwise height sum <= t, by the
            # star or the disjoint-edge condition. Thus at most one exceeds t/2.
            cuts=[(v,1) for l in ins[h] for (j,s),v in jt[l,h].items() if s==t and 2*j>t]
            if cuts:row(cuts+[(i,-1)],0)
    for p in pt:
        s={e:var(0,12) for e in pt if e!=p}
        row([(i,1) for i in s.values()]+[a for e in s for a in ht(y[p|e])],12,True)
        for h in H:
            if not h&p:continue
            es=[e for e in s if e&h]
            row(ht(z[h])+[(s[e],-1) for e in es]+[a for e in es for a in ht(y[p|e],-1)],0)
    for g in H+[E]:
        w={e:var(0,12) for e in pt if e&g}
        row([(v,1) for v in w.values()]+([] if g==E else ht(z[g],-1)),12 if g==E else 0,True)
        for s in (L+H if g==E else ins[g]):
            row(ht(y[s] if s in y else z[s])+[(v,-1) for e,v in w.items() if e&s],0)
    row([(i,-v) for i,v in vcoef.items()],1727)
    n=len(lo)
    A=[coo_matrix((vals[k],(rows[k],cols[k])),shape=(len(rhs[k]),n),dtype=np.int64).tocsr() for k in (0,1)]
    c=np.zeros(n,dtype=np.int64)
    for i,v in pcoef.items():c[i]=v
    return A,[np.array(r,dtype=np.int64) for r in rhs],np.array(lo),np.array(hi),np.array(integ),c,y,z
def root(m):
    (U,A),(b,e),lo,hi,_,c,_,_=m
    r=linprog(c,A_ub=U,b_ub=b,A_eq=A,b_eq=e,bounds=list(zip(lo,hi)),method='highs',
              options={'time_limit':10})
    if not r.success:return r.status,None
    den=10**6
    lam=np.minimum(0,np.rint(den*r.ineqlin.marginals)).astype(np.int64)
    mu=np.rint(den*r.eqlin.marginals).astype(np.int64)
    # Certify weak duality using integer arithmetic, with explicit overflow bound.
    assert (int(abs(U).sum())*int(max(abs(lam),default=0))+
            int(abs(A).sum())*int(max(abs(mu),default=0))+den*int(max(abs(c))))<2**62
    red=den*c-U.T@lam-A.T@mu
    dot=lambda a,b:sum(int(x)*int(y) for x,y in zip(a,b))
    return 0,Fraction(165*den+dot(b,lam)+dot(e,mu)+dot(red,np.where(red>=0,lo,hi)),den)
Bs=list(reps(L,G))
ss=[(B,6,None) for B in Bs]+[(B,5,T) for B in Bs for T in reps(H,[g for g in G if g[B]==B])]
print("line/plane counts",len(L),len(H),"shards",len(ss),"tools",[(k,shutil.which(k)) for k in ("g++","z3","scip","soplex")],flush=True)
closed=[];open_=[]
for B,u,T in ss:
    if time.monotonic()-start>235:break
    m=build(B,u,T)
    status,lb=root(m)
    tag=(nm(B),u,nm(T) if T else '-')
    print(tag,"exact root P lower bound",str(lb) if lb is not None else "unavailable:"+str(status),flush=True)
    if lb is not None and lb>-1:closed.append(tag)
    else:open_.append((B,u,T))
print("root exclusions",len(closed),"of",len(closed)+len(open_),flush=True)
# Try the closest unresolved roots first; solver status alone never closes a shard.
for B,u,T in open_[:5]:
    if time.monotonic()-start>265:break
    (U,A),(b,e),lo,hi,integ,c,y,z=build(B,u,T)
    r=milp(c,integrality=integ,bounds=Bounds(lo,hi),
           constraints=(LinearConstraint(U,-np.inf,b),LinearConstraint(A,e,e),LinearConstraint(c,-np.inf,-166)),
           options={'time_limit':4,'mip_rel_gap':0})
    print("MIP",nm(B),u,nm(T) if T else '-',r.status,flush=True)
    if r.x is not None:
        print("VERIFY CANDIDATE",[(nm(l),j) for l in L for j,i in y[l].items() if j and r.x[i]>.5],
              [(nm(h),t) for h in H for t,i in z[h].items() if t and r.x[i]>.5],flush=True)
        break
```
