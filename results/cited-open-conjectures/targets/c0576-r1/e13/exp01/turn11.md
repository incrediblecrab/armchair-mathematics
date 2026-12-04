```python
import itertools as it, math
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
M=E+H; F=[0]+[1<<p for p in range(8)]+M+[255]
ix={m:i for i,m in enumerate(M)}
inc=np.array([[int(t&h==t) for h in H] for t in E],dtype=int)
U=np.eye(109,dtype=np.int64); one,X,Y=U[:3]
mu=U[45:53]; z={(p,t):U[53+7*p+i] for p in range(8)
                 for i,t in enumerate(t for t in range(8) if t!=p)}
group=[]
for l,m,n in it.permutations(range(1,8),3):
    if l^m==n:continue
    for t in range(8):
        g=[t^(l if p&1 else 0)^(m if p&2 else 0)^(n if p&4 else 0) for p in range(8)]
        group.append({h:sum(1<<g[p] for p in pts(h)) for h in M})
def model(e,f,k):
    ht={m:0*one for m in F}
    for m in M:
        ht[m]=int(e&m==e)*X+(int(f&m==f)*Y if f else 0)+(U[3+ix[m]] if m not in (e,f) else 0)
    ht[255]=X+(Y if f else 0)+k*one
    rows=[ht[255]-4*one]
    for h in H:
        rows.append(ht[255]-ht[h]-3*one)
        for p in pts(h):rows.append(ht[h]-sum(ht[t] for t in E if t&h==t and t>>p&1))
        for t in E:
            if t&h==t and t<(h^t):rows.append(ht[h]-ht[t]-ht[h^t])
    for t in E:rows.append(ht[255]+2*ht[t]-sum(ht[h] for h in H if h&t==t))
    pack=rows.copy()
    for u in F:
        for v in F:
            if u==v or u&v!=u:continue
            mid=[t for t in M if t not in (u,v) and t&u==u and t&v==t]
            def ext(cand,used,cv):
                for j,t in enumerate(cand):
                    if (t^u)&used:continue
                    a=cv+ht[u]-ht[t];pack.append(a)
                    ext(cand[j+1:],used|(t^u),a)
            ext(mid,0,ht[v]-ht[u])
    rows.append(ht[255]-sum(mu))
    for m in M:rows.append(sum(mu[p] for p in pts(m))-ht[m])
    for p in range(8):
        rows.append(ht[255]-sum(z[p,t] for t in range(8) if t!=p))
        for t in range(8):
            if t!=p:rows.append(z[p,t]-ht[(1<<p)|(1<<t)])
        for h in H:
            if h>>p&1:rows.append(sum(z[p,t] for t in pts(h) if t!=p)-ht[h])
    return np.unique(np.stack(pack)[:,:45],axis=0),np.unique(np.stack(rows),axis=0)

# Minimize common violation, treating only 42 residual heights and
# the unbounded mark as variables. Independently certify every rejection.
def lp_builder(D,free):
    fixed=3-free
    T=sparse.csr_matrix(np.column_stack([D[:,free],D[:,3:],np.ones(len(D),dtype=int)]))
    goal=np.zeros(T.shape[1],dtype=np.int64);goal[-1]=1
    def feasible(fix,yl,yh,lo,hi):
        shift=np.r_[yl,lo,np.zeros(65,dtype=np.int64)]
        rhs=-D[:,0]-D[:,fixed]*fix-T@shift
        upper=[None if yh is None else yh-yl]+list(map(int,hi-lo))+[None]*65
        rr=linprog(goal,A_ub=-T,b_ub=-rhs,bounds=[(0,u) for u in upper],method="highs-ds")
        assert rr.success
        if rr.fun<1e-8:return True
        raw=-rr.ineqlin.marginals; ids=np.flatnonzero(raw>1e-10)
        ff=[Fraction(raw[j]).limit_denominator(100000) for j in ids]
        den=math.lcm(*(v.denominator for v in ff)); assert den<10**11
        w=np.zeros(len(D),dtype=np.int64);w[ids]=[int(v*den) for v in ff]
        cost=goal*den-T.T@w;val=int(rhs@w)
        for j in np.flatnonzero(cost<0):
            assert upper[j] is not None
            val+=int(cost[j])*upper[j]
        assert val>0
        return False
    return feasible

# Width two, arbitrary skew marks >=2, WITHOUT first-obstruction cuts.
e,f=40,192; un=[t for t in E if t not in (e,f)]
I=inc[[ix[t] for t in un]]; through=inc[[ix[e],ix[f]]].T; skew=1-I@through
R,D=model(e,f,2);feasible=lp_builder(D,2)
assert R[:,1:3].min()>=0
R=R[R[:,0]+2*R[:,1:3].sum(axis=1)+2*np.minimum(R[:,3:],0).sum(axis=1)<0]
dirs,di=np.unique(R[:,1:3],axis=0,return_inverse=True)
neu=(R[:,1:3]==0).all(axis=1);rp=np.maximum(R[:,3:],0);rn=np.minimum(R[:,3:],0)
stab=np.array([[H.index(g[h]) for h in H] for g in group if g[e]==e and g[f]==f])
stats=Counter();sample=[]
for bits in range(1<<14):
    b=np.array([(bits>>j)&1 for j in range(14)],dtype=int)
    if any(tuple(b[p])>tuple(b) for p in stab):continue
    eligible=np.flatnonzero(I@b==3)
    ids=np.array([ix[un[j]] for j in eligible],dtype=int)
    lo=np.zeros(42,dtype=int);hi=np.ones(42,dtype=int)
    lo[28:]=2*b;hi[28:]=1+b;hi[ids]=2;hi[[ix[e],ix[f]]]=0
    initial=R[:,0]+rp@hi+rn@lo
    if initial[neu].min()<0:continue
    def branch(j,c,ab,num):
        if c[neu].min()<0:return
        if j<len(ids):
            t=ids[j]
            hi[t]=1;branch(j+1,c-rp[:,t],ab,num);hi[t]=2
            lo[t]=2;branch(j+1,c+2*rn[:,t],ab+skew[eligible[j]],num+1);lo[t]=0
            return
        stats["leaves"]+=1
        A,B=map(int,ab)
        if A+B<=2:return
        margins=np.full(len(dirs),30000,dtype=int);np.minimum.at(margins,di,c)
        for x in range(2,A+B):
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
                stats["P-negative intervals"]+=1
                if feasible(x,yl,yh,lo,hi):
                    stats["unresolved"]+=1
                    if len(sample)<12:sample.append((bits,[t for t in un if lo[ix[t]]==2],x,yl,yh,A,B,num))
    branch(0,initial,b@through,0)
print("two skew marks k=2 without first-orbit restrictions",dict(stats),"unresolved",sample,flush=True)

# Single mark x=a-4. Every other line coplanar with it is <=1
# by the gap. A skew line >=2 gives a previously treated two-mark
# width 0,1,2. Otherwise all other lines are binary. Then
# P=3*x+1-sum_{H not containing e} C3(c_H), c_H<=4.
e=3
R,D=model(e,None,4); feasible=lp_builder(D,1)
J=[h for h in H if h&e!=e]; through=[h for h in H if h&e==e]
stab=np.array([[J.index(g[h]) for h in J] for g in group if g[e]==e])
conflict=set()
for i,j in it.combinations(range(11),2):
    u=J[i]&J[j]
    if u in E and any(u&h==u for h in through):
        # delta_u>=0 gives c_i+c_j <=4+2*b_u-d_h<=5.
        conflict.add((i,j))
stats=Counter();samples=[]
def high_sets(t,ss):
    if t<11:
        yield from high_sets(t+1,ss)
        if all((j,t) not in conflict for j in ss):yield from high_sets(t+1,ss+[t])
    else:yield ss
for ss in high_sets(0,[]):
    for vals in it.product((3,4),repeat=len(ss)):
        w=np.zeros(11,dtype=int);w[ss]=vals
        if any(tuple(w[p])>tuple(w) for p in stab):continue
        hi_x=(sum(1 if v==3 else 4 for v in vals)-2)//3
        if hi_x<2:continue
        stats["P-negative plane patterns"]+=1
        lo=np.zeros(42,dtype=int);hi=np.ones(42,dtype=int);hi[ix[e]]=0
        for h,v in zip(J,w):
            lo[ix[h]]=v;hi[ix[h]]=v if v else 2
        # The Y_e coefficients of all pack rows are nonnegative.
        assert R[:,1].min()>=0
        if np.min(R[:,0]+hi_x*R[:,1]+np.maximum(R[:,3:],0)@hi+np.minimum(R[:,3:],0)@lo)<0:continue
        stats["after disjoint cuts"]+=1
        if feasible(0,2,hi_x,lo,hi):
            stats["unresolved"]+=1
            if len(samples)<15:samples.append((w.tolist(),hi_x))
print("single edge k=4 with all remaining edges binary",dict(stats),"unresolved",samples)
```
