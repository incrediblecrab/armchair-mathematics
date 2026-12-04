```python
import itertools as it, math
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Finish the width-two, two-skew-line slice. Keep x fixed but y
# unbounded. Both sign tests then give linear inequalities in y.
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
F=[0]+[1<<p for p in range(8)]+E+H+[255]; M=E+H
e,f=40,192; un=[t for t in E if t not in (e,f)]
mi={m:i for i,m in enumerate(M)}; fi={m:i for i,m in enumerate(F)}
inc=np.array([[int(t&h==t) for h in H] for t in E],dtype=int)
I=inc[[mi[t] for t in un]]
through=inc[[mi[e],mi[f]]].T
skew=1-I@through
assert set(skew.ravel())=={0,1}

# Columns: constant, x, y, 42 residual heights, 64 witness masses.
eye=np.eye(109,dtype=np.int32); one,X,Y=eye[:3]
mu=eye[45:53]; z={(p,t):eye[53+7*p+i] for p in range(8)
                    for i,t in enumerate(t for t in range(8) if t!=p)}
ht={m:0*one for m in F}
for m in M:
    ht[m]=int(m&e==e)*X+int(m&f==f)*Y+(eye[3+mi[m]] if m not in (e,f) else 0)
ht[255]=X+Y+2*one
cuts=[]
def cut(v):cuts.append(v)
for h in H:
    cut(ht[255]-ht[h]-3*one)
    for p in pts(h):cut(ht[h]-sum(ht[t] for t in E if t&h==t and t>>p&1))
    for t in E:
        if t&h==t and t<(h^t):cut(ht[h]-ht[t]-ht[h^t])
for t in E:cut(ht[255]+2*ht[t]-sum(ht[h] for h in H if h&t==t))
# Earlier first-obstruction orbits: empty, single line, single plane,
# coplanar disjoint line pair. The current marks must both be >=3.
cut(ht[255]-6*one)
for t in E:cut(ht[255]-ht[t]-5*one)
for h in H:cut(ht[255]-ht[h]-3*one)
for t,u in it.combinations(E,2):
    if not t&u and (t|u) in H:cut(ht[255]-ht[t]-ht[u]-3*one)
# All disjoint interval packings, to prune before introducing masses.
for u in F:
    for v in F:
        if u==v or u&v!=u:continue
        mid=[t for t in M if t not in (u,v) and t&u==u and t&v==t]
        def extend(cand,used,cv):
            for j,t in enumerate(cand):
                if (t^u)&used:continue
                vv=cv+ht[u]-ht[t];cut(vv)
                extend(cand[j+1:],used|(t^u),vv)
        extend(mid,0,ht[v]-ht[u])
R=np.unique(np.stack(cuts)[:,:45],axis=0)
assert R[:,1:3].min()>=0
R=R[R[:,0]+3*R[:,1:3].sum(axis=1)+2*np.minimum(R[:,3:],0).sum(axis=1)<0]
dirs,di=np.unique(R[:,1:3],axis=0,return_inverse=True)
neu=(R[:,1:3]==0).all(axis=1)
rp=np.maximum(R[:,3:],0);rn=np.minimum(R[:,3:],0)

# For the full LP omit redundant disjoint-pack rows. They remain
# valid as the outer filter above, including the earlier-orbit cuts.
cuts=[]
cut(ht[255]-sum(mu))
for m in M:cut(sum(mu[p] for p in pts(m))-ht[m])
for h in H:
    cut(ht[255]-ht[h]-3*one)
    for p in pts(h):cut(ht[h]-sum(ht[t] for t in E if t&h==t and t>>p&1))
    for t in E:
        if t&h==t and t<(h^t):cut(ht[h]-ht[t]-ht[h^t])
for t in E:
    cut(ht[255]+2*ht[t]-sum(ht[h] for h in H if h&t==t))
    cut(ht[255]-ht[t]-5*one)
for t,u in it.combinations(E,2):
    if not t&u and (t|u) in H:cut(ht[255]-ht[t]-ht[u]-3*one)
for p in range(8):
    cut(ht[255]-sum(z[p,t] for t in range(8) if t!=p))
    for t in range(8):
        if t!=p:cut(z[p,t]-ht[(1<<p)|(1<<t)])
    for h in H:
        if h>>p&1:cut(sum(z[p,t] for t in pts(h) if t!=p)-ht[h])
D=np.unique(np.stack(cuts),axis=0)
# Variables are (y,42 residuals,64 masses,common violation).
T=sparse.csr_matrix(np.column_stack([D[:,2:],np.ones(len(D),dtype=int)]))
goal=np.zeros(T.shape[1],dtype=np.int64);goal[-1]=1
def check_lp(x,yl,yh,lo,hi):
    shift=np.r_[yl,lo,np.zeros(65,dtype=np.int64)]
    rhs=-D[:,0]-D[:,1]*x-T@shift
    upper=[None if yh is None else yh-yl]+list(map(int,hi-lo))+[None]*65
    rr=linprog(goal,A_ub=-T,b_ub=-rhs,bounds=[(0,u) for u in upper],method="highs-ds")
    assert rr.success
    if rr.fun<1e-8:return rr.x+shift
    raw=-rr.ineqlin.marginals; ids=np.flatnonzero(raw>1e-10)
    ff=[Fraction(raw[j]).limit_denominator(100000) for j in ids]
    den=math.lcm(*(v.denominator for v in ff))
    assert den<10**11
    w=np.zeros(len(D),dtype=np.int64);w[ids]=[int(v*den) for v in ff]
    cost=goal*den-T.T@w
    val=int(rhs@w)
    for j in np.flatnonzero(cost<0):
        assert upper[j] is not None
        val+=int(cost[j])*upper[j]
    assert val>0
    return None

stab=[]
for l,m,n in it.permutations(range(1,8),3):
    if l^m==n:continue
    for t in range(8):
        g=[t^(l if p&1 else 0)^(m if p&2 else 0)^(n if p&4 else 0) for p in range(8)]
        im=lambda h:sum(1<<g[p] for p in pts(h))
        if im(e)==e and im(f)==f:stab.append([H.index(im(h)) for h in H])
def C2(t):return t*(t-1)//2
def C3(t):return t*(t-1)*(t-2)//6
def score(x,y,rv):
    b=rv[:28].copy();b[mi[e]]=x;b[mi[f]]=y
    c=rv[28:]+through@np.array([x,y]);a=x+y+2
    delta=a+2*b-inc@c
    return (int(a**3-sum(c**3)+sum(2*b**3-3*delta*b**2)),
            int(C3(a-1)-sum(C3(c))+sum((1-delta)*C2(b)+2*C3(b))))
stats=Counter(); samples=[]; hist=Counter()
for bits in range(1<<14):
    b=np.array([(bits>>j)&1 for j in range(14)],dtype=np.int32)
    if any(tuple(b[p])>tuple(b) for p in stab):continue
    eligible=np.flatnonzero(I@b==3)
    ids=np.array([mi[un[j]] for j in eligible],dtype=int)
    lo=np.zeros(42,dtype=np.int64);hi=np.ones(42,dtype=np.int64)
    lo[28:]=2*b;hi[28:]=1+b;hi[ids]=2
    hi[[mi[e],mi[f]]]=0
    initial=R[:,0]+rp@hi+rn@lo
    if initial[neu].min()<0:continue
    def branch(j,c,ab,num):
        if c[neu].min()<0:return
        if j<len(ids):
            t=ids[j]
            hi[t]=1;branch(j+1,c-rp[:,t],ab,num);hi[t]=2
            lo[t]=2;branch(j+1,c+2*rn[:,t],ab+skew[eligible[j]],num+1);lo[t]=0
            return
        stats["threshold leaves"]+=1
        A,B=map(int,ab)
        if A+B<=3:return
        margins=np.full(len(dirs),30000,dtype=int);np.minimum.at(margins,di,c)
        for x in range(3,A+B):
            yl=x;yh=None
            for (dx,dy),cc in zip(dirs,margins):
                cv=int(cc)+int(dx)*x
                if dy:yl=max(yl,-(cv//int(dy)))
                elif cv<0:break
            else:
                slope=x-B;off=num-A*x
                if slope>0:yh=(-1-off)//slope
                elif slope<0:yl=max(yl,-((-1-off)//(-slope)))
                elif off>=0:continue
                if yh is not None and yl>yh:continue
                stats["P-negative x intervals"]+=1
                v0,p0=score(x,0,lo);v1,p1=score(x,1,lo)
                assert (p0,p1-p0)==(off,slope)
                # Unknown binary planes contain no height-two residual
                # line; lowering them increases V after dropping all
                # unknown binary lines. Each dropped line adds <=2.
                v0+=2*int(np.sum(hi[:28]-lo[:28]))
                dv=v1-score(x,0,lo)[0]
                if dv>0:yl=max(yl,-((v0-1)//dv))
                elif dv<0:yh=(v0-1)//(-dv) if yh is None else min(yh,(v0-1)//(-dv))
                elif v0<1:continue
                if yh is not None and yl>yh:continue
                stats["after volume bound"]+=1
                witness=check_lp(x,yl,yh,lo,hi)
                if witness is None:
                    stats["checked rational infeasibility"]+=1;continue
                stats["LP unresolved"]+=1
                hist[x]+=1
                if len(samples)<8:
                    samples.append((bits,[un[j] for j in eligible if lo[mi[un[j]]]==2],
                                    x,yl,yh,A,B,num,float(witness[0])))
    branch(0,initial,b@through,0)
print("two skew marks, k=2, all heights:",dict(stats))
print("unresolved by smaller mark:",sorted(hist.items()),"samples:",samples)
```
