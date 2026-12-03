```python
import os
for z in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[z] = "1"

import time
from itertools import combinations
from collections import Counter
import numpy as np
from scipy.optimize import linprog, minimize

# The eight templates whose clipped ratio-8 boxes remained open.
hard = """
3dfe76dedf5ff0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1
767bbb7f779bf0 77b7addedf1ff0 7cf67efee767cc 7cf73f776fb3e8
""".split()
others = """
357bf3bfafd7f8 3779d79fdfebf8 3797dfa7bfdbf4 3ed3dfbfafd3f0
3fdb5ebfafd3f0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8
5fc7bf3fafd3f0 7677db7f77cbd8 775b7afef71ff0 776b9fbfb7d3f0
777b1fbfb7d3f0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0
7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7d4d7ef6ffabe8
7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4 3797df8fdfebf4
37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8
3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0
5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c
5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0
7763dfbfb7e3f0
""".split()
assert len(set(hard+others))==49
n=11; full=2047
I=np.eye(n,dtype=np.int64); J=np.ones(n,np.int64)
V=((np.arange(2048)[:,None]>>np.arange(n))&1).astype(np.int64)
pairs=list(combinations(range(n),2)); ii,jj=np.triu_indices(n)
fac=1+(ii!=jj).astype(int); diag=np.diag_indices(n)
q=32; unit=q**4
def omega(a):
    w=[0]*2048
    for s in range(1,2048):
        b=s&-s;t=s^b
        w[s]=max(w[t],1+w[t&a[b.bit_length()-1]])
    return np.array(w)
def partition(w):
    return np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2)))

# Use BOTH identities at a violating maximizer on the actual E:
# C=D_x^(-1/2) B_+ D_x^(-1/2) >=0 (PSD),
# sum_j x_j Eij Cij = sum_j x_j Cij² = F and Cii>=F/(3/4)>3/4.
# For ANY t_i>=0 not identically zero put aij=(2+t_i+t_j)/4.
# Then sum_ij xi xj (2 aij Eij Cij - Cij²) = F sum_i t_i xi.
# Add 2<D_x K D_x,C> >=0 and complete squares. This gives
# a quadratic NECESSARY strict inequality with rational K>=0.
# Unlike a usual Gram residual, the fitted t can challenge individual rows.

class Case:
    def __init__(self,h):
        a=[0]*n
        for e,(i,j) in enumerate(pairs):
            if int(h,16)>>e&1:a[i]|=1<<j;a[j]|=1<<i
        self.A=A=np.array([[(v>>j)&1 for j in range(n)] for v in a],np.int64)
        w=omega(a);assert w[-1]==4 and not partition(w)
        self.M=M=np.zeros_like(A)
        for i,j in pairs:
            if A[i,j]:
                a[i]^=1<<j;a[j]^=1<<i
                M[i,j]=M[j,i]=int(partition(omega(a)))
                a[i]^=1<<j;a[j]^=1<<i
        self.optional=A-M
        P=[]
        for i in range(n):
            P.append(J-4*I[i])
            for b,c in ((0,1),(1,8),(1,4)):
                P.append(16*(c-b)**2*A[i]-9*c*c*I[i]-9*c*(c-2*b)*J)
        self.P=np.array(P)
        self.base=[unit*(8*(np.outer(J-I[i],A[i])+np.outer(A[i],J-I[i]))-9)
                   for i in range(n)]
        # Existence of a good four-labeling is sufficient. Include all
        # ways of labeling outsiders by a missed vertex of an anchor K4.
        labs=set()
        from itertools import product
        for K in combinations(range(n),4):
            if not all(A[i,j] for i,j in combinations(K,2)):continue
            choices=[[t for t,k in enumerate(K) if not A[i,k]] for i in range(n)]
            for f in product(*choices):
                labs.add(tuple(f[i]==f[j] for i,j in pairs))
        self.labs=np.zeros((len(labs),n,n),np.int64)
        for k,L in enumerate(sorted(labs)):
            for (i,j),same in zip(pairs,L):
                self.labs[k,i,j]=self.labs[k,j,i]=(1+4*A[i,j])*int(same)-(1-A[i,j])
        self.L=self.labs[:,ii,jj].astype(float)
        self.cache={}
        self.fits=0
        self.seed=None
        self.gram(np.ones((n,n))/n**2,90)
        self.baselen=len(self.cache)

    def store(self,R):
        R=R//max(1,int(np.gcd.reduce(abs(R).ravel())))
        key=R.tobytes()
        self.cache[key]=R
        return R

    def gram(self,W,steps):
        W=np.maximum(W,0);W=W/max(W.sum(),1.e-20)
        E=self.A; M=self.M; O=self.optional
        if self.seed is None:
            e,U=np.linalg.eigh(E.astype(float))
            B=U*np.sqrt(np.maximum(-e,0)+.002)
            start=np.r_[B.ravel(),np.ones(n)]
        else:start=self.seed
        def fg(z):
            B=z[:-n].reshape(n,n);t=z[-n:];K=B@B.T
            a=.5+(t[:,None]+t)/4
            pre=(K+a)**2;absent=K*K
            delta=pre-absent
            # Smooth maximum only in the fitting oracle.
            den=np.hypot(delta,.001)
            p=M+O*(.5+.5*delta/den)
            val=absent+M*delta+O*.5*(delta+den)
            loss=np.maximum(0,.75-np.diag(K))
            val[diag]-=loss**2
            g=2*W*(K+p*a);g[diag]+=2*np.diag(W)*loss
            x=W.sum(1)
            obj=np.sum(W*val)-(9/16)*(x@t)
            gt=(W*p*(K+a)).sum(1)-(9/16)*x
            return obj,np.r_[(2*g@B).ravel(),gt]
        opt=minimize(fg,start,jac=True,method="L-BFGS-B",
                     bounds=[(None,None)]*(n*n)+[(0,24)]*n,
                     options={"maxiter":steps,"ftol":1.e-10,"maxcor":7})
        if self.seed is None:self.seed=opt.x.copy()
        H=np.rint(q*opt.x[:-n].reshape(n,n)).astype(np.int64)
        T=np.clip(np.rint(256*opt.x[-n:]),0,6144).astype(np.int64)
        if not T.any():T[:]=1
        K=H@H.T; ts=T[:,None]+T
        a=512+ts
        assert np.max(abs(K))+np.max(a)<150000
        pre=(K+a*E)**2
        R=np.where(M,pre,np.maximum(pre,K*K))-1152*ts
        R[diag]-=np.maximum(0,768-np.diag(K))**2
        self.fits+=1
        return self.store(R)

    def node(self,l,u,inherit,cycles):
        free=np.flatnonzero(l<u)
        C=l+V[:1<<len(free),:len(free)]@(I[free]*(u-l)[free,None])
        N=C.sum(1)
        assert np.all(N>0)
        N2=N*N
        P=self.P@C.T
        if np.any(np.max(P,axis=1)<=0):return True,None,None,"linear"
        xs=C/N[:,None]
        # Fixed-row upper bounds by independent interpolation of the box
        # coordinates. For a negative diagonal, tangent at *any* m is
        # valid; the corner penalty is (-Rii)(C_i-m_i)^2, not necessarily
        # the much larger worst-case midpoint penalty for every corner.
        Rs=[]; vals=[];sc=[];keys=set(); ref=(l+u)//2
        def addR(R,m):
            neg=np.maximum(0,-np.diag(R))
            key=(R.tobytes(),tuple(m[neg>0]))
            if key in keys:return
            keys.add(key)
            assert 4*int(N.max())**2*int(np.max(abs(R)))+int(neg.sum())*int(max(u))**2<2**62
            v=np.sum((C@R)*C,axis=1)+((C-m)**2)@neg
            Rs.append(R);vals.append(v);sc.append(max(1,int(np.max(abs(v)))))
        def addLinear(v):
            Rs.append(None);vals.append(v);sc.append(max(1,int(np.max(abs(v)))))
        for v in P:addLinear(v)
        for R in self.base+list(inherit)+list(self.cache.values())[:self.baselen]:addR(R,ref)
        xx=(l+u)/(l+u).sum()
        addR(self.gram(np.outer(xx,xx),38),ref)
        def labels(W,m,num):
            x=self.L@(W[ii,jj]*fac)
            for k in np.argsort(x)[:num]:addR(self.labs[k],m)
        labels(np.outer(xx,xx),ref,6)
        ix=np.array([0,len(C)-1]) if len(C)>1 else np.array([0])
        for z in range(cycles):
            D=np.array(vals);sc0=np.array(sc)
            if np.any(np.max(D,axis=1)<=0):return True,None,None,"single"
            G=D/sc0[:,None]
            for it in range(50):
                lp=linprog(np.r_[np.zeros(len(G)),1.],A_ub=np.c_[G[:,ix].T,-np.ones(len(ix))],
                           b_ub=np.zeros(len(ix)),A_eq=[np.r_[np.ones(len(G)),0]],b_eq=[1.],
                           bounds=[(0,None)]*len(G)+[(None,None)],method="highs-ds")
                assert lp.success,lp.message
                al=np.maximum(lp.x[:-1],0);agg=al@G;j=int(np.argmax(agg))
                if agg[j]<1.e-9:
                    pos=np.flatnonzero(al>1.e-12)
                    # Use exact multipliers with individual denominators;
                    # extremely different row scales cannot round a useful
                    # multiplier to zero merely because its row is large.
                    from fractions import Fraction
                    from math import lcm
                    y=[Fraction(round(float(al[k])*(1<<42)),(1<<42)*int(sc0[k])) for k in pos]
                    L=lcm(*(x.denominator for x in y))
                    dy=np.array([x.numerator*(L//x.denominator) for x in y],dtype=object)
                    if any(dy) and max(dy@D[pos].astype(object))<=0:
                        return True,None,None,"mix"
                if j in ix or agg[j]<=lp.x[-1]+1.e-9 or it==49:break
                ix=np.r_[ix,j]
            prob=np.maximum(-lp.ineqlin.marginals,0)
            prob/=prob.sum()
            active=np.flatnonzero(al>1.e-7)
            keep=[Rs[k] for k in active if Rs[k] is not None]
            cw=C[ix];mean=prob@cw
            W=(cw.T*prob)@cw;W/=W.sum()
            if z+1==cycles:break
            old=len(vals);m=np.clip(np.rint(mean).astype(int),l,u)
            for R in keep:addR(R,m)
            labels(W,m,8)
            addR(self.gram(W,55),m)
            # Reuse other globally valid Grams when they separate this
            # moment. Negatives on the diagonal are handled afterwards.
            cand=list(self.cache.values())
            vals0=np.array([np.sum(W*r)/max(1,np.max(abs(r))) for r in cand])
            for k in np.argsort(vals0)[:4]:addR(cand[k],m)
            if len(vals)==old:break
        var=np.maximum(0,prob@(cw.astype(float)**2)-mean*mean)
        return False,keep,(mean,var),"open"

    def run(self,ratio,deadline,cap=300,anchor=None):
        # With an anchor, max weight is set to 64 by homogeneity; this box
        # permits all ratios, not just integer bags. Zero support is routed
        # to <=10 types; strict tests apply only to full-support maximizers.
        if anchor is None:l=4*J;u=4*ratio*J
        else:l=0*J;u=64*J;l[anchor]=64
        stack=[(l,u,[])];why=Counter();nodes=0
        while stack and time.monotonic()<deadline and nodes<cap:
            l,u,inh=stack.pop();nodes+=1
            ok,keep,dist,kind=self.node(l,u,inh,7 if nodes==1 else 4);why[kind]+=1
            if ok:continue
            mean,var=dist
            if max(u-l)<=1:stack.append((l,u,keep));break
            ix=np.flatnonzero(u-l>=2)
            j=int(ix[np.argmax((var[ix]+.02*(u[ix]-l[ix])**2)/(1+l[ix]+u[ix])**1.3)])
            k=int(np.clip(np.rint(.55*mean[j]+.225*(u[j]+l[j])),l[j]+1,u[j]-1))
            l2=l.copy();l2[j]=k;u2=u.copy();u2[j]=k
            stack.extend([(l2,u,keep),(l,u2,keep)])
        return nodes,len(stack),dict(why)

start=time.monotonic();cases={};passed=[];at16=[];anchored={}
for h in hard:
    o=cases[h]=Case(h)
    res=o.run(8,min(start+180,time.monotonic()+13))
    if res[1]==0:passed.append(h)
    print("outstanding ratio-8 box",h,res,"elapsed",round(time.monotonic()-start,1),flush=True)
print("cumulative ratio-8 maximizer exclusion",75+len(passed),"/83",flush=True)
for h in others+passed:
    if time.monotonic()-start>142:break
    if h not in cases:cases[h]=Case(h)
    res=cases[h].run(16,min(start+150,time.monotonic()+6.5))
    if res[1]==0:at16.append(h)
    print("ratio-16 box",h,res,"elapsed",round(time.monotonic()-start,1),flush=True)
for h in ["3eb5dfbf9fe3f0","357bf3bfafd7f8","3dfe76dedf5ff0"]:
    if time.monotonic()-start>241:break
    if h not in cases:cases[h]=Case(h)
    o=cases[h];closed=[]
    for i in range(n):
        if time.monotonic()-start>251:break
        res=o.run(None,min(start+260,time.monotonic()+4.5),anchor=i)
        if res[1]==0:closed.append(i)
        print("unbounded-ratio maximum-bag anchor",h,i,res,"elapsed",round(time.monotonic()-start,1),flush=True)
    anchored[h]=closed
print("new ratio-8 masks",passed,"new ratio-16 masks",at16,
      "unrestricted closed maximum-bag anchors",anchored)
```
