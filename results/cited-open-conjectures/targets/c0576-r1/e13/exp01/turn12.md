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
M=E+H
ix={m:i for i,m in enumerate(M)}
inc=np.array([[int(e&h==e) for h in H] for e in E],dtype=int)
U=np.eye(108,dtype=np.int64)
one,x=U[:2]; mu=U[44:52]
z={(p,t):U[52+7*p+i] for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
def model(e,r,first=False):
    a=x+r*one
    v={m:int(e&m==e)*x+(U[2+ix[m]] if m!=e else 0) for m in M}
    rows=[a-4*one,a-sum(mu)]
    for m in M:rows.append(sum(mu[p] for p in pts(m))-v[m])
    for h in H:
        rows.append(a-v[h]-3*one)
        for p in pts(h):rows.append(v[h]-sum(v[t] for t in E if t&h==t and t>>p&1))
        for t in E:
            if t&h==t and t<(h^t):rows.append(v[h]-v[t]-v[h^t])
    for t in E:rows.append(a+2*v[t]-sum(v[h] for h in H if h&t==t))
    for p in range(8):
        rows.append(a-sum(z[p,t] for t in range(8) if t!=p))
        for t in range(8):
            if t!=p:rows.append(z[p,t]-v[(1<<p)|(1<<t)])
        for h in H:
            if h>>p&1:rows.append(sum(z[p,t] for t in pts(h) if t!=p)-v[h])
    if first:
        for l in range(4):
            for ss in it.combinations(M,l):
                used=sum(m.bit_count() for m in ss)
                if used==len({p for m in ss for p in pts(m)}):
                    rows.append(a-sum(v[m] for m in ss)-((3*(8-used)+3)//4)*one)
        for m in (40,204,240):rows.append(v[m]-(2 if m in E else 4)*one)
    return np.unique(np.stack(rows),axis=0)

def cert(T,rhs,goal,rr,upper):
    raw=-rr.ineqlin.marginals
    inds=np.flatnonzero(raw>1e-10)
    ff=[Fraction(raw[i]).limit_denominator(100000) for i in inds]
    den=math.lcm(*(f.denominator for f in ff));assert den<10**11
    yy=np.zeros(len(raw),dtype=np.int64);yy[inds]=[int(t*den) for t in ff]
    cost=goal*den-T.T@yy
    val=int(rhs@yy)
    for i in np.flatnonzero(cost<0):
        assert upper[i] is not None
        val+=int(cost[i])*int(upper[i])
    return Fraction(val,den)
def C2(t):return t*(t-1)//2
def C3(t):return t*(t-1)*(t-2)//6
def score(e,r,u,rv):
    b=rv[:28].copy();b[ix[e]]=u
    c=rv[28:]+u*inc[ix[e]]
    d=u+r+2*b-inc@c
    return (int((u+r)**3-sum(c**3)+sum(2*b**3-3*d*b*b)),
            int(C3(u+r-1)-sum(C3(c))+sum((1-d)*C2(b)+2*C3(b))))

# Last unrestricted width-two pattern from turn 11. Reparametrize
# with the long line 192 as the single mark; then a=u+4.
e=192; r=4; f=40; bits=956
D=model(e,r)
T=sparse.csr_matrix(np.column_stack([D[:,1:],np.ones(len(D),dtype=int)]))
goal=np.zeros(T.shape[1],dtype=np.int64);goal[-1]=1
w=np.array([(bits>>j)&1 for j in range(14)])
lo=np.zeros(42,dtype=int);hi=np.ones(42,dtype=int)
lo[28:]=2*w+2*inc[ix[f]];hi[28:]=1+w+2*inc[ix[f]]
for t in [f,20,24,36]:lo[ix[t]]=hi[ix[t]]=2
hi[ix[e]]=0
stats=Counter(); hits=[]
def bb(lo,hi,ul,uh):
    stats["nodes"]+=1
    shift=np.r_[ul,lo,np.zeros(65,dtype=np.int64)]
    rhs=-D[:,0]-T@shift
    upper=[None if uh is None else uh-ul]+list(map(int,hi-lo))+[None]*65
    rr=linprog(goal,A_ub=-T,b_ub=-rhs,bounds=[(0,v) for v in upper],method="highs-ds")
    assert rr.success
    if rr.fun>1e-8:
        assert cert(T,rhs,goal,rr,upper)>0
        stats["rational infeasibility"]+=1;return
    sol=rr.x+shift
    opt=np.flatnonzero(hi>lo)
    if len(opt):
        # Exhaust *all* assignments, even if the LP solution happens
        # to be integral: volume could change on other binary leaves.
        j=int(max(opt,key=lambda i:abs(sol[1+i]-round(sol[1+i]))))
        h=hi.copy();h[j]=lo[j];bb(lo,h,ul,uh)
        l=lo.copy();l[j]=hi[j];bb(l,hi,ul,uh)
        return
    stats["binary leaves"]+=1
    v0,p0=score(e,r,0,lo);v1,p1=score(e,r,1,lo)
    assert score(e,r,2,lo)==(2*v1-v0,2*p1-p0)
    assert (p0,p1-p0)==(1,-1)
    dv=v1-v0
    if dv>0:ul=max(ul,-((v0-1)//dv))
    elif dv<0:uh=(v0-1)//(-dv) if uh is None else min(uh,(v0-1)//(-dv))
    elif v0<1:return
    if uh is not None and ul>uh:return
    # Minimize violation on the remaining possible big ray.
    shift[0]=ul;rhs=-D[:,0]-T@shift;upper[0]=None if uh is None else uh-ul
    rr=linprog(goal,A_ub=-T,b_ub=-rhs,bounds=[(0,v) for v in upper],method="highs-ds")
    assert rr.success
    if rr.fun>1e-8:
        assert cert(T,rhs,goal,rr,upper)>0
        stats["volume interval rigorously infeasible"]+=1
    else:
        stats["potential hit"]+=1
        if len(hits)<5:hits.append((ul,uh,lo.tolist(),v0,dv))
bb(lo,hi,3,None)
print("last width-two branch:",dict(stats),hits,flush=True)

# Orbit 11 projected onto r=a-u, v=b40, i=c204-u, j=c240-u.
# Offset identity and already-tested widths give few bounded budgets.
# Bound each residual height at each such specialization; for speed,
# only retain the coordinate-wise maximum size of the subsequent
# threshold search, not any infeasibility conclusion from a solver flag.
e=192; f=40
for k in (3,4):
    print("orbit 11 k",k,flush=True)
    for r in range(6 if k==3 else 5,7 if k==3 else 9):
        D=model(e,r,True)
        T=sparse.csr_matrix(D[:,1:]); rhs=-D[:,0]
        goal0=np.zeros(T.shape[1],dtype=np.int64)
        for v in range(2,5):
            s=r-v
            if s<3 or s>k:continue
            for i in range(s+1):
                j=2*r-v-k-i
                if not i<=j<=s:continue
                l=np.zeros(T.shape[1],dtype=int)
                ub=[None]*len(l)
                for m,val in [(e,0),(f,v),(204,i),(240,j)]:
                    l[1+ix[m]]=val;ub[1+ix[m]]=0
                rrhs=rhs-T@l
                # Phase I with checked Farkas-style lower bound.
                phase=sparse.hstack([T,np.ones((T.shape[0],1),dtype=int)],format="csr")
                goal=np.r_[goal0,1]; bu=ub+[None]
                rr=linprog(goal,A_ub=-phase,b_ub=-rrhs,bounds=[(0,h) for h in bu],method="highs-ds")
                assert rr.success
                if rr.fun>1e-8:
                    assert cert(phase,rrhs,goal,rr,bu)>0
                    print(" ",(r,v,i,j),"infeasible");continue
                intervals={}
                for m in M:
                    col=1+ix[m]
                    if ub[col]==0:
                        intervals[m]=(l[col],l[col]);continue
                    pair=[]
                    for sg in (1,-1):
                        goal=goal0.copy();goal[col]=sg
                        rr=linprog(goal,A_ub=-T,b_ub=-rrhs,bounds=[(0,h) for h in ub],method="highs-ds")
                        assert rr.success,(m,rr.message)
                        pair.append(math.ceil(cert(T,rrhs,goal,rr,ub))+sg*l[col])
                    intervals[m]=(int(pair[0]),-int(pair[1]))
                def num(m):
                    a,b=intervals[m]
                    return max(0,b-max(2,a)+1)+int(a<=1)
                print(" ",(r,v,i,j),"threshold rectangle",math.prod(num(m) for m in M),
                      "edge boxes",dict(Counter(intervals[m] for m in E)),
                      "plane boxes",dict(Counter(intervals[m] for m in H)),flush=True)
```
