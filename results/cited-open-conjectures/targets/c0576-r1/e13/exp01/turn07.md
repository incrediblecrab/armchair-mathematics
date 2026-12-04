```python
import itertools as it, math
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
allf=[0]+[1<<p for p in range(8)]+E+H+[255]
def c2(t):return t*(t-1)//2
def c3(t):return t*(t-1)*(t-2)//6
def score(a,b,c):
    dd={f:a+2*u-sum(c[h] for h in H if h&f==f) for f,u in b.items()}
    return (a**3-sum(x**3 for x in c.values())+sum(2*u**3-3*dd[f]*u*u for f,u in b.items()),
            c3(a-1)-sum(c3(x) for x in c.values())+sum((1-dd[f])*c2(u)+2*c3(u) for f,u in b.items()))

# Two skew marks, k=0,1: verify the multiaffine score symbolically,
# including arbitrary independent binary residual heights at k=1.
import sympy as sy
e,f=40,192
x,y=sy.symbols("x y")
for k in (0,1):
    b={m:(x if m==e else y if m==f else 0) for m in E}
    c={h:((x if h&e==e else 0)+(y if h&f==f else 0)) for h in H}
    def cp(t):return t*(t-1)/2
    def ct(t):return t*(t-1)*(t-2)/6
    from sympy import Integer
    b={m:sy.sympify(v) for m,v in b.items()};c={m:sy.sympify(v) for m,v in c.items()}
    a=x+y+k
    d={m:a+2*b[m]-sum(c[h] for h in H if h&m==m) for m in E}
    p=ct(a-1)-sum(ct(v) for v in c.values())+sum((1-d[m])*cp(b[m])+2*ct(b[m]) for m in E)
    vol=a**3-sum(v**3 for v in c.values())+sum(2*b[m]**3-3*d[m]*b[m]**2 for m in E)
    if k==1:
        # Distinct unmarked lines of height one give zero direct P
        # summand; no line-line coupling. Each plane can be increased
        # by one independently without changing P at these heights.
        for h in H:
            assert sy.expand(sum(cp(b[t]) for t in E if t&h==t)-cp(c[h]))==0
    print("orbit 4 k",k,"P",sy.factor(p),"V at zero residual flat heights",sy.factor(vol))

# Orbit 13: isolated marked edge plus the half-weight triangle.
e=24; tri=[96,160,192]
assert all(not any(h&t==t and h&e==e for h in H) for t in tri)
eye=np.eye(107,dtype=np.int64)
a=eye[0]; vec=dict(zip(E+H,eye[1:43])); mu=eye[43:51]
z={(p,t):eye[51+7*p+i] for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
rows=[]; rhs=[]
def cut(v,b=0):rows.append(v);rhs.append(b)
cut(a,4);cut(a-sum(mu))
for m in E+H:cut(sum(mu[p] for p in pts(m))-vec[m])
for h in H:
    cut(a-vec[h],3)
    for p in pts(h):cut(vec[h]-sum(vec[t] for t in E if h&t==t and t>>p&1))
    for t in E:
        if t&h==t and t<(h^t):cut(vec[h]-vec[t]-vec[h^t])
for t in E:cut(a+2*vec[t]-sum(vec[h] for h in H if t&h==t))
for p in range(8):
    cut(a-sum(z[p,t] for t in range(8) if t!=p))
    for t in range(8):
        if t!=p:cut(z[p,t]-vec[(1<<p)|(1<<t)])
    for h in H:
        if h>>p&1:cut(sum(z[p,t] for t in pts(h) if t!=p)-vec[h])
prior=[]
for l in range(4):
    for ss in it.combinations(E+H,l):
        use=sum(t.bit_count() for t in ss)
        if use==len(set(p for t in ss for p in pts(t))):
            prior.append((1,ss,(3*(8-use)+3)//4))
        elif l==3 and all(i&j for i,j in it.combinations(ss,2)) and not(ss[0]&ss[1]&ss[2]):
            prior.append((2,ss,(3*(16-use)+3)//4))
for q,ss,d in prior:cut(q*a-sum(vec[t] for t in ss),d)
for t in [e]+tri:cut(vec[t],2)
off=2*(a-vec[e])-sum(vec[t] for t in tri)
cut(off);cut(-off)
B=sparse.csr_matrix(np.stack(rows)); rhs=np.array(rhs)
def bound(c):
    rr=linprog(c,A_ub=-B,b_ub=-rhs,bounds=(0,None),method="highs-ds")
    assert rr.success
    raw=-rr.ineqlin.marginals; ids=np.flatnonzero(raw>1e-10)
    ff=[Fraction(raw[i]).limit_denominator(10000) for i in ids]
    den=math.lcm(*(f.denominator for f in ff)); assert den<10**8
    yy=np.zeros(len(raw),dtype=np.int64); yy[ids]=[int(t*den) for t in ff]
    assert np.all(B.T@yy<=c*den)
    return math.ceil(Fraction(int(rhs@yy),den))

# Store every disjoint interval packing, single demands included.
pack=[]
for l in allf:
    for h in allf:
        if l==h or l&h!=l:continue
        middle=[t for t in E+H if t!=h and t!=l and l&t==l and t&h==t]
        def extend(cand,used,ss):
            for j,t in enumerate(cand):
                if (t^l)&used:continue
                v=ss+(t,);pack.append((l,h,v))
                extend(cand[j+1:],used|(t^l),v)
        extend(middle,0,())
for k in (3,4):
    rhs[-2:]=[k,-k]
    resid={m:v-int(e&m==e)*vec[e] for m,v in vec.items() if m!=e}
    bounds={m:(bound(v),-bound(-v)) for m,v in resid.items()}
    rlim=(bound(a-vec[e]),-bound(vec[e]-a))
    assert all(bounds[m][1]<=1 for m in E if m not in tri+[e])
    J=[h for h in H if bounds[h][1]>=2]
    print("orbit 13 k",k,"r",rlim,"variable plane bounds",[(h,bounds[h]) for h in J],flush=True)
    # Represent each interval bound by [1,u,r,t0,t1,t2,j0,...].
    # Favorable endpoints for discarded binary variables only weaken cuts.
    V=np.eye(6+len(J),dtype=np.int64)
    lo={m:0*V[0] for m in allf}; hi=lo.copy()
    lo[255]=hi[255]=V[1]+V[2];lo[e]=hi[e]=V[1]
    for j,t in enumerate(tri):lo[t]=hi[t]=V[3+j]
    for m in resid:
        if m in tri:continue
        w=V[1] if e&m==e else 0*V[0]
        if m in J:lo[m]=hi[m]=w+V[6+J.index(m)]
        else:
            lo[m]=w+bounds[m][0]*V[0]; hi[m]=w+bounds[m][1]*V[0]
    cuts=[hi[h]+(len(ss)-1)*hi[l]-sum(lo[t] for t in ss) for l,h,ss in pack]
    cuts.extend(q*hi[255]-sum(lo[t] for t in ss)-d*V[0] for q,ss,d in prior)
    cuts.extend(hi[255]+2*hi[t]-sum(lo[h] for h in H if h&t==t) for t in E)
    cuts.extend(hi[255]-lo[h]-3*V[0] for h in H)
    cuts.extend(hi[h]-sum(lo[t] for t in E if t&h==t and t>>p&1) for h in H for p in pts(h))
    cuts=np.unique(np.stack(cuts),axis=0)
    # Remove any cut dominated by another with identical nonconstant coefficients.
    dic={}
    for v in cuts:
        key=tuple(v[1:]);dic[key]=min(int(v[0]),dic.get(key,10**9))
    cuts=np.array([[z,*s] for s,z in dic.items()],dtype=np.int32)
    count=Counter(); hits=[]; neg=[]
    for tt in it.product(*(range(bounds[t][0],bounds[t][1]+1) for t in tri)):
        if (k+sum(tt))%2:continue
        r=(k+sum(tt))//2
        if not rlim[0]<=r<=rlim[1]:continue
        # Fixing the triangle, all planes individually dominate its stars.
        jlo=[max(bounds[h][0],max(sum(v for t,v in zip(tri,tt) if t&h==t and t>>p&1)
                                  for p in pts(h))) for h in J]
        jhi=[bounds[h][1] for h in J]
        if any(l>h for l,h in zip(jlo,jhi)):continue
        # Reduce rows again after specializing r,tt. For fixed plane
        # residuals each inequality is affine in the single integer u.
        vv=cuts[:,0]+cuts[:,2:6]@np.array([r,*tt])
        dic={}
        for i,v in enumerate(cuts):
            key=tuple(v[[1,*range(6,len(v))]]);dic[key]=min(dic.get(key,10**9),int(vv[i]))
        cc=np.array([[c,*key] for key,c in dic.items()],dtype=np.int32)
        least=cc[:,0]+np.maximum(cc[:,2:],0)@jlo+np.minimum(cc[:,2:],0)@jhi
        cc=cc[(cc[:,1]<0)|(least+2*cc[:,1]<0)]
        grid=it.product(*(range(l,h+1) for l,h in zip(jlo,jhi)))
        while True:
            batch=list(it.islice(grid,1024))
            if not batch:break
            X=np.array(batch,dtype=np.int32); count["plane profiles"]+=len(X)
            const=cc[:,0]+X@cc[:,2:].T
            lower=np.full(len(X),2,dtype=int); upper=np.full(len(X),10**8,dtype=int)
            for j,du in enumerate(cc[:,1]):
                if du>0:lower=np.maximum(lower,-(const[:,j]//du))
                elif du<0:upper=np.minimum(upper,const[:,j]//(-du))
                else:upper[const[:,j]<0]=-1
            for xx,ul,uh in zip(X[lower<=upper],lower[lower<=upper],upper[lower<=upper]):
                count["feasible necessary ray intervals"]+=1
                def vp(u):
                    b=dict.fromkeys(E,0);b[e]=u;b.update(zip(tri,tt))
                    c={h:(u if e&h==e else 0)+(int(xx[J.index(h)]) if h in J else bounds[h][0]) for h in H}
                    return score(u+r,b,c)
                v0,p0=vp(0);v1,p1=vp(1)
                # Unknown height-one lines never contribute to P. Increasing
                # a dropped binary plane by one changes P by sum C2(b)-C2(c),
                # zero as it contains no triangle line and c is 0 or u.
                assert all(not any(t&h==t for t in tri) for h in H if h not in J)
                dp=p1-p0;dv=v1-v0
                if dp>0:uh=min(uh,(-1-p0)//dp)
                elif dp<0:ul=max(ul,-((-1-p0)//(-dp)) if False else -(( -1-p0)//(-dp)))
                elif p0>=0:continue
                if ul>uh:continue
                count["P-negative intervals"]+=1
                # Upper bound on V: each forgotten binary line contributes
                # at most 2 by its actual delta>=0. Once those summands are
                # dropped, lowering a binary plane increases V since the
                # only retained line it can contain is e.
                extra=2*sum(bounds[t][1] for t in E if t not in [e]+tri)
                if dv>0:ul=max(ul,-((v0+extra-1)//dv))
                elif dv<0:uh=min(uh,(v0+extra-1)//(-dv))
                elif v0+extra<1:continue
                if ul<=uh:
                    count["P-negative intervals with possible V positive"]+=1
                    if len(hits)<8:hits.append((r,tt,xx.tolist(),int(ul),int(uh),v0,dv,p0,dp,extra))
    print("k",k,"counts",dict(count),"first unresolved",hits,flush=True)
```
