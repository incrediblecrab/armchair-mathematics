```python
import itertools as it, math, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Last integral slice, orbit 5, k=1. Search the actual sign, not just
# nonliftability. Use the six-core P formula: binary lost line heights
# and binary excesses at the three lost points make zero contribution
# to the difference in P. Keep the FULL eight-point interval LP.
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and
   np.bitwise_xor.reduce(pts(m))==0]
allM=E+H
ix={m:j+1 for j,m in enumerate(allM)}
core=252
L=[e for e in E if e&core==e]
J=[h for h in H if (h&core).bit_count()>=3]
e0,h0=12,240
assert e0 in L and h0 in J
C2=lambda n:n*(n-1)//2
C3=lambda n:n*(n-1)*(n-2)//6
I={e:[h for h in J if h&e==e] for e in L}
U=np.eye(107,dtype=np.int64);a=U[0];v={m:U[ix[m]] for m in allM}
mu=U[43:51]
z={(p,t):U[51+7*p+i] for p in range(8)
   for i,t in enumerate(t for t in range(8) if t!=p)}
rows=[];ds=[]
def cut(x,d=0):rows.append(x);ds.append(d)
cut(a,6);cut(a-sum(mu))
for m in allM:cut(sum(mu[p] for p in pts(m))-v[m])
for h in H:
    cut(a-v[h],3)
    for p in pts(h):cut(v[h]-sum(v[e] for e in E if e&h==e and e>>p&1))
    for e in E:
        if e&h==e and e<(h^e):cut(v[h]-v[e]-v[h^e])
for e in E:
    cut(a+2*v[e]-sum(v[h] for h in H if h&e==e))
    cut(a-v[e],5)
for e,f in it.combinations(E,2):
    if not e&f:cut(a-v[e]-v[f],3)
for p in range(8):
    cut(a-sum(z[p,t] for t in range(8) if t!=p))
    for t in range(8):
        if t!=p:cut(z[p,t]-v[(1<<p)|(1<<t)])
    for h in H:
        if h>>p&1:cut(sum(z[p,t] for t in pts(h) if t!=p)-v[h])
off=a-v[e0]-v[h0];cut(off,1);cut(-off,-1)
# The following bounds were certified in turn 10. They are necessary;
# no assertion of nefness or bigness is made for relaxed survivors.
for e in E:
    if e not in L:cut(-v[e],-1)
for h in H:
    if h not in J:
        cut(v[h]-v[h&core]);cut(v[h&core]-v[h],-1)
# Stabilizer of the marked edge and plane. Lex leaders are not imposed
# as numeric orderings except for comparisons at their first moved flat.
G=[]
for l,m,n in it.permutations(range(1,8),3):
    if l^m==n:continue
    for t in range(8):
        p=[t^(l if q&1 else 0)^(m if q&2 else 0)^(n if q&4 else 0) for q in range(8)]
        im=lambda h:sum(1<<p[j] for j in pts(h))
        if im(e0)==e0 and im(h0)==h0:G.append({h:im(h) for h in L+J})
seq=[h for h in J if h!=h0]+[e for e in L if e!=e0]
for g in G:
    for m in seq:
        if g[m]!=m:cut(v[m]-v[g[m]]);break
base=sparse.csr_matrix(np.stack(rows));rhs=np.array(ds,dtype=np.int64)
def cert(T,r,c,rr,upper):
    y=-rr.ineqlin.marginals; ids=np.flatnonzero(y>1e-10)
    ff=[Fraction(y[j]).limit_denominator(100000) for j in ids]
    den=math.lcm(*(f.denominator for f in ff)); yy=[int(f*den) for f in ff]
    if max([den]+yy)<10**10:
        w=np.zeros(len(y),dtype=np.int64);w[ids]=yy
        cost=c*den-T.T@w;value=int(r@w)
    else:
        cost=[int(z)*den for z in c];value=0
        for j,s in zip(ids,yy):
            value+=int(r[j])*s
            for pos in range(T.indptr[j],T.indptr[j+1]):
                cost[T.indices[pos]]-=s*int(T.data[pos])
    for j,u in enumerate(cost):
        if u<0:
            assert upper[j] is not None
            value+=int(u)*int(upper[j])
    return Fraction(value,den)
def scores(A,vals):
    b={e:int(vals[ix[e]]) for e in L}
    c={h:int(vals[ix[h]]) for h in J}
    d={e:A+(len(I[e])-1)*b[e]-sum(c[h] for h in I[e]) for e in L}
    return (A**3-sum(t**3 for t in c.values())+
            sum((len(I[e])-1)*b[e]**3-3*d[e]*b[e]**2 for e in L),
            C3(A-1)-sum(C3(t) for t in c.values())+
            sum((1-d[e])*C2(b[e])+(len(I[e])-1)*C3(b[e]) for e in L))
def search(A,x,seconds):
    deadline=time.monotonic()+seconds
    mn=np.zeros(107,dtype=np.int64);mx=np.full(107,A,dtype=np.int64)
    for e in E:mx[ix[e]]=min(A-5,A-3,1 if e not in L else A)
    for h in H:mx[ix[h]]=A-3
    for m,val in [(0,A),(ix[e0],x),(ix[h0],A-x-1)]:
        mn[m]=mx[m]=val
    for h in H:
        if h&e0==e0:mn[ix[h]]=max(mn[ix[h]],x)
    # Specialized exact LP coordinate bounds greatly reduce widths.
    for m in L+J:
        j=ix[m]
        if mn[j]==mx[j]:continue
        for sg in (-1,1):
            c=sg*U[j]; b=rhs-base@mn; upper=mx-mn
            rr=linprog(c,A_ub=-base,b_ub=-b,bounds=list(zip(np.zeros(107),upper)),method="highs-ds")
            if not rr.success:
                assert rr.status==2
                break
            bd=math.ceil(cert(base,b,c,rr,upper))+sg*mn[j]
            if sg>0:mn[j]=max(mn[j],bd)
            else:mx[j]=min(mx[j],-bd)
        else:continue
        break
    if np.any(mx<mn):return "bounds excluded",{},[]
    # LP extended formulation: each variable edge chooses a convex
    # combination of the discrete heights {0/1 bucket,2,...}. We use
    # one auxiliary product per threshold: w*t where w=[b>=t+1],
    # t here a plane height. A tighter single McCormick product uses
    # the SUM of the planes over that edge plus its exact lower bound.
    # Integer solution => necessary rows; LP infeasibility certified.
    nc=107; local=[]; extraS=[]
    def extra(terms,d=0):local.append((terms,int(d)))
    pconstant=C3(A-1);pcoef={}
    def plus(j,u):pcoef[j]=pcoef.get(j,0)+int(u)
    for e in L:
        be=ix[e]; k=len(I[e])-1
        # Core delta formula gives increment from b=t to t+1:
        # -t*(A+k*t+k-1-sum c) + (k-2)*C2(t) cancels?
        # Direct difference below avoids any restriction on k.
        def univar(t):return (1-A-k*t)*C2(t)+k*C3(t)
        fixed=int(mn[be])
        pconstant+=univar(fixed)
        for h in I[e]:plus(ix[h],C2(fixed))
        wl=[]
        for t in range(fixed,int(mx[be])):
            w=nc;nc+=1;wl.append(w)
            extraS.append((0,1))
            plus(w,univar(t+1)-univar(t))
            if t:
                ch=[ix[h] for h in I[e]];le=sum(mn[j] for j in ch)
                he=min(sum(mx[j] for j in ch),A+k*int(mx[be])+1)
                # The -1 core center-degree lower bound does not imply
                # a core-line delta bound. Use only elementary box bounds.
                he=sum(mx[j] for j in ch)
                prod=nc;nc+=1;extraS.append((0,he))
                plus(prod,t)
                extra([(prod,1),(w,-le)])
                extra([(prod,1),(w,-he)]+[(j,-1) for j in ch],-he)
                extra([(prod,-1),(w,he)])
                extra([(prod,-1),(w,le)]+[(j,1) for j in ch],le)
        eq=[(be,1)]+[(w,-1) for w in wl]
        extra(eq,fixed);extra([(j,-v) for j,v in eq],-fixed)
        for w,t in zip(wl,wl[1:]):extra([(w,1),(t,-1)])
    # Concave plane loss is lowered by the chord. Rebuild only these
    # 11 rows on box refinement; the exact sublevel is attained on
    # integer leaves.
    for h in J:
        s=nc;nc+=1;extraS.append((0,C3(int(mx[ix[h]]))));plus(s,-1)
    sr={h:nc-len(J)+j for j,h in enumerate(J)}
    extra([(j,-v) for j,v in pcoef.items()],pconstant+1)
    ar=np.zeros((len(local),nc),dtype=np.int64)
    for i,(ts,d) in enumerate(local):
        for j,t in ts:ar[i,j]+=t
    T0=sparse.vstack([sparse.hstack([base,sparse.csr_matrix((base.shape[0],nc-107),dtype=np.int64)]),
                      sparse.csr_matrix(ar)],format="csr");b0=np.r_[rhs,[d for ts,d in local]]
    mn=np.r_[mn,[b[0] for b in extraS]];mx=np.r_[mx,[b[1] for b in extraS]]
    goal=np.r_[np.zeros(nc,dtype=np.int64),1]
    stats=Counter();examples=[];todo=[(mn,mx)]
    while todo and time.monotonic()<deadline:
        l,h=todo.pop();stats["nodes"]+=1
        ar=np.zeros((len(J),nc),dtype=np.int64);ds=[]
        for i,m in enumerate(J):
            j=ix[m];L0=int(l[j]);H0=int(h[j]);df=max(1,H0-L0)
            dv=C3(H0)-C3(L0)
            ar[i,j]=dv;ar[i,sr[m]]=-df;ds.append(dv*L0-df*C3(L0))
        B=sparse.vstack([T0,sparse.csr_matrix(ar)],format="csr")
        T=sparse.hstack([B,np.ones((B.shape[0],1),dtype=np.int64)],format="csr")
        r=np.r_[b0,ds]-B@l;upper=list(map(int,h-l))+[None]
        rr=linprog(goal,A_ub=-T,b_ub=-r,bounds=[(0,v) for v in upper],method="highs-ds")
        assert rr.success
        if rr.fun>1e-8:
            assert cert(T,r,goal,rr,upper)>0
            stats["exact dual exclusion"]+=1;continue
        sol=rr.x[:-1]+l
        # Branch on threshold variables, not just the line height, to
        # force exact products. At fixed original coordinates, P from
        # the ring formula itself suffices irrespective of auxiliary LP.
        cand=[ix[m] for m in L+J if l[ix[m]]<h[ix[m]]]
        if not cand:
            vol,p=scores(A,l)
            if p<0:
                stats["P negative projected leaves"]+=1
                if vol>0:
                    stats["P negative, core volume positive"]+=1
                    if len(examples)<2:examples.append((vol,p,l[[ix[m] for m in L+J]].tolist()))
            continue
        def weight(j):
            width=h[j]-l[j];t=sol[j];frac=abs(t-round(t))
            return (width*(0.6+frac)*(1.3 if j>28 else 1),width)
        j=max(cand,key=weight);m=(l[j]+h[j])//2
        h1=h.copy();h1[j]=m;l1=l.copy();l1[j]=m+1
        todo.extend([(l,h1),(l1,h)])
    return ("exhausted" if not todo else "cutoff"),dict(stats),examples
start=time.monotonic()
for A in range(7,16):
    for x in range(2,A-4):
        if time.monotonic()-start>242:break
        status,c,ex=search(A,x,min(11,245-(time.monotonic()-start)))
        print("orbit5 k=1 (a,b12,c240)",(A,x,A-x-1),status,c,"examples",ex,flush=True)
    if time.monotonic()-start>242:break
print("core score order",L,J,"elapsed",round(time.monotonic()-start,1))
```
