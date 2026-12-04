```python
import itertools as it, math, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Orbit 11: certify P-sublevel exclusions by lower chords of the
# integer-concave plane summands. No upper cutoff on the line height u.
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
M=E+H
ix={m:i for i,m in enumerate(M)}
F=[0]+[1<<p for p in range(8)]+M+[255]
inc=np.array([[int(t&h==t) for h in H] for t in E],dtype=np.int64)
e=192; f=40
ce=inc[ix[e]]
skew=(inc@ce==0)
C2=lambda t:t*(t-1)//2
C3=lambda t:t*(t-1)*(t-2)//6
U=np.eye(108,dtype=np.int64);one,u=U[:2];mu=U[44:52]
z={(p,t):U[52+7*p+i] for p in range(8) for i,t in enumerate(t for t in range(8) if t!=p)}
hp={m:0*one for m in F}
for m in M:hp[m]=int(e&m==e)*u+(U[2+ix[m]] if m!=e else 0)
prior=[]
for l in range(4):
    for ss in it.combinations(M,l):
        use=sum(t.bit_count() for t in ss)
        if use==len({p for t in ss for p in pts(t)}):
            prior.append((ss,(3*(8-use)+3)//4))
def make(r,v,i,j):
    a=hp[255]=u+r*one
    rows=[a-4*one,a-sum(mu)]
    for m in M:rows.append(sum(mu[p] for p in pts(m))-hp[m])
    for h in H:
        rows.append(a-hp[h]-3*one)
        for p in pts(h):rows.append(hp[h]-sum(hp[t] for t in E if t&h==t and t>>p&1))
        for t in E:
            if t&h==t and t<(h^t):rows.append(hp[h]-hp[t]-hp[h^t])
    for t in E:rows.append(a+2*hp[t]-sum(hp[h] for h in H if h&t==t))
    for p in range(8):
        rows.append(a-sum(z[p,t] for t in range(8) if t!=p))
        for t in range(8):
            if t!=p:rows.append(z[p,t]-hp[(1<<p)|(1<<t)])
        for h in H:
            if h>>p&1:rows.append(sum(z[p,t] for t in pts(h) if t!=p)-hp[h])
    for ss,d in prior:rows.append(a-sum(hp[t] for t in ss)-d*one)
    for m,b in [(40,2),(204,4),(240,4)]:rows.append(hp[m]-b*one)
    for m,b in [(e,0),(f,v),(204,i),(240,j)]:
        q=U[2+ix[m]]-b*one
        rows.extend([q,-q])
    D=np.unique(np.stack(rows),axis=0)
    return sparse.csr_matrix(D[:,1:]),-D[:,0]

def dual(T,rhs,goal,rr,upper):
    raw=-rr.ineqlin.marginals; ids=np.flatnonzero(raw>1e-10)
    ff=[Fraction(raw[j]).limit_denominator(100000) for j in ids]
    den=math.lcm(*(f.denominator for f in ff));yy=[int(f*den) for f in ff]
    assert max([den]+yy)<10**11
    w=np.zeros(len(raw),dtype=np.int64);w[ids]=yy
    costs=goal*den-T.T@w; val=int(rhs@w)
    for j in np.flatnonzero(costs<0):
        assert upper[j] is not None
        val+=int(costs[j])*int(upper[j])
    return Fraction(val,den)

start=time.monotonic()
def search(spec,seconds):
    r,v,i,j=spec
    T,rhs=make(*spec)
    zero=np.zeros(T.shape[1],dtype=np.int64)
    def opt(col,sg):
        g=zero.copy();g[col]=sg
        rr=linprog(g,A_ub=-T,b_ub=-rhs,bounds=(0,None),method="highs-ds")
        assert rr.success
        return math.ceil(dual(T,rhs,g,rr,[None]*len(g)))
    ul=opt(0,1)
    lo=np.array([opt(1+t,1) for t in range(42)],dtype=np.int64)
    hi=np.array([-opt(1+t,-1) for t in range(42)],dtype=np.int64)
    # All projected inequalities with nonnegative u coefficient are
    # monotone in u. Use their u-neutral part as cheap box rejections.
    cheap=[]
    for bot in F:
        for top in F:
            if bot==top or top&bot!=bot:continue
            mid=[t for t in M if t not in (bot,top) and bot&t==bot and top&t==t]
            def ext(rest,used,cv):
                for k,t in enumerate(rest):
                    if used&(t^bot):continue
                    p=cv+hp[bot]-hp[t]
                    if p[1]==0:cheap.append(p[:44])
                    ext(rest[k+1:],used|(t^bot),p)
            ext(mid,0,hp[top]-hp[bot])
    raw=T.toarray()
    for val,row in zip(rhs,raw):
        if row[0]==0 and not row[43:].any():cheap.append(np.r_[-val,row[:43]])
    A=np.unique(np.stack(cheap),axis=0)
    pos=np.maximum(A[:,2:],0);neg=np.minimum(A[:,2:],0)
    keep=A[:,0]+pos@lo+neg@hi<0
    const=A[keep,0];pos=pos[keep];neg=neg[keep]
    def boxok(l,h):
        return not len(const) or (const+pos@h+neg@l).min()>=0

    through=np.flatnonzero(ce)
    heavy=[t for t in range(28) if hi[t]>=2 and hi[t]!=lo[t]]
    choices=[([(lo[t],1)] if lo[t]<=1 else [])+
             [(b,b) for b in range(max(2,lo[t]),hi[t]+1)] for t in heavy]
    stats=Counter(); samples=[]; stop=False; deadline=time.monotonic()+seconds
    for vals in it.product(*choices):
        if time.monotonic()>deadline or stop:break
        l=lo.copy();h=hi.copy()
        for t,(mn,mx) in zip(heavy,vals):l[t]=mn;h[t]=mx
        if not boxok(l,h):continue
        b=np.where(l[:28]>=2,l[:28],0)
        bc=C2(b)
        linear=bc@inc
        pbase=int(C3(r-1)+sum((1-r-2*b)*bc+2*C3(b)))
        for cc in it.product(*(range(l[28+t],h[28+t]+1) for t in through)):
            ll=l.copy();hh=h.copy()
            ll[28+through]=hh[28+through]=cc
            if not boxok(ll,hh):continue
            ps=int(C2(r-1)-sum(C2(np.array(cc)))-sum(bc[skew]))
            stats["root boxes"]+=1
            def rec(l,h):
                nonlocal stop
                if stop:return
                if time.monotonic()>deadline:stop=True;return
                lc=l[28:];hc=h[28:]
                gl=linear*lc-C3(lc);gh=linear*hc-C3(hc)
                if ps>=0 and pbase+ps*ul+np.minimum(gl,gh).sum()>=0:
                    stats["endpoint exclusions"]+=1;return
                diff=hc-lc; den=math.lcm(*map(int,np.maximum(diff,1)))
                slopes=(gh-gl)*(den//np.maximum(diff,1))
                intercept=den*pbase+int((den*gl-lc*slopes).sum())
                row=zero.copy();row[0]=-ps*den;row[29:43]=-slopes
                B=sparse.vstack([T,sparse.csr_matrix(row[None,:])],format="csr")
                rrhs=np.r_[rhs,intercept+den]
                # Chord inequality is necessary even when the interval
                # is a singleton. Common relaxation proves infeasibility.
                A=sparse.hstack([B,np.ones((B.shape[0],1),dtype=np.int64)],format="csr")
                goal=np.r_[zero,1];shift=np.r_[ul,l,np.zeros(65,dtype=np.int64)]
                br=rrhs-A@shift
                upper=[None]+list(map(int,h-l))+[None]*65
                rr=linprog(goal,A_ub=-A,b_ub=-br,bounds=[(0,t) for t in upper],method="highs-ds")
                assert rr.success
                stats["chord LPs"]+=1
                if rr.fun>1e-8:
                    assert dual(A,br,goal,rr,upper)>0
                    stats["exact dual exclusions"]+=1;return
                sol=rr.x+shift
                # Split non-affine chords first; keep affine or binary
                # coordinates relaxed. Survivors are not called feasible.
                cand=np.flatnonzero((diff>=2)&(hc>=3))
                if not len(cand):
                    stats["unresolved affine boxes"]+=1
                    if len(samples)<3:
                        samples.append((ps,[(M[t],int(l[t]),int(h[t])) for t in range(42)
                                           if l[t]>=2 or (t>=28 and h[t]>=2)],float(sol[0])))
                    return
                t=int(max(cand,key=lambda j:(diff[j]*(hc[j]-1),diff[j])))
                m=(l[28+t]+h[28+t])//2
                h1=h.copy();h1[28+t]=m
                if boxok(l,h1):rec(l,h1)
                l1=l.copy();l1[28+t]=m+1
                if boxok(l1,h):rec(l1,h)
            rec(ll,hh)
    print("orbit11",spec,"status","CUTOFF" if stop or time.monotonic()>deadline else "exhausted",
          dict(stats),"sample nonexcluded affine boxes",samples,flush=True)

for spec in [(5,2,2,2),(6,3,2,3),(6,2,3,3),(7,3,3,4)]:
    search(spec,50)
print("elapsed",round(time.monotonic()-start,1))
```
