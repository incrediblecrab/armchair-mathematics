```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k]="1"
import time, math
from itertools import combinations
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

masks="""
357bf3bfafd7f8 3779d79fdfebf8 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3fdb5ebfafd3f0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 7677db7f77cbd8 767adeff6fd3f0 767bbb7f5fb3f0 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7b8d76feffd3f0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(masks))==52
n=11; allv=(1<<n)-1
ii,jj=np.triu_indices(n); off=ii!=jj; d=len(ii)
I=np.eye(n,dtype=np.int64); J=np.ones(n,dtype=np.int64)
pairs=list(combinations(range(n),2))
sub=np.arange(1,1<<(n-1))
S=((sub[:,None]>>np.arange(n))&1).astype(np.int64)
SS=S[:,ii]*S[:,jj]; TT=(1-S[:,ii])*(1-S[:,jj]); ST=1-SS-TT
Ts=np.array([v for v in range(20,301) if 14400%v==0],dtype=np.int64)
Vs=14400//Ts

def primitive(r):
    return r//np.maximum(1,np.gcd.reduce(abs(r),axis=-1,keepdims=True))

def omega(a):
    w=[0]*(1<<n)
    for s in range(1,len(w)):
        b=s&-s; t=s^b
        w[s]=max(w[t],1+w[t&a[b.bit_length()-1]])
    return np.array(w)
def partition(w):
    return np.any(((w<=1)&(w[::-1]<=3))|((w<=2)&(w[::-1]<=2)))

def prepare(h):
    A=np.zeros((n,n),np.int64); M=A.copy(); a=[0]*n
    for k,(i,j) in enumerate(pairs):
        if int(h,16)>>k&1:
            A[i,j]=A[j,i]=1; a[i]|=1<<j; a[j]|=1<<i
    w=omega(a)
    assert w[-1]==4 and not partition(w)
    for i,j in pairs:
        if A[i,j]:
            a[i]^=1<<j; a[j]^=1<<i
            M[i,j]=M[j,i]=int(partition(omega(a)))
            a[i]^=1<<j; a[j]^=1<<i
    fixed=[]
    # Fractional coloring by independent sets. A rational nonnegative
    # cover gives k <= sum(b)/min_v coverage(v); rounding cannot invalidate it.
    inds=np.flatnonzero(w==1)
    E=((inds[:,None]>>np.arange(n))&1)
    lp=linprog(np.ones(len(E)),A_ub=-E.T,b_ub=-J,bounds=(0,None),method="highs")
    assert lp.success
    b=np.rint(np.maximum(0,lp.x)*100800).astype(np.int64)
    k=Q(int(b.sum()),int(min(b@E)))
    fixed.append(primitive(16*(k.numerator-k.denominator)*A[ii,jj]-9*k.numerator))
    # At a violating maximizer X=B_+/sqrt(F) is PSD and diag(X^2)=x.
    # For S and T=complement write a=x(S), b=x(T), t=||X_ST||_F^2.
    # PSD implies t<=ab. The two diagonal block contributions to sqrt(F)
    # are <=p*a*sqrt(a-t)+q*b*sqrt(b-t), with p,q the smaller-block
    # budgets (1-1/omega). Their sum is <=p*a^2+q*b^2+(p+q)(ab-t)/2.
    # The crossing contribution is <=alpha*t+e/alpha, e=sum_ST Aij xi xj.
    # Thus for alpha>=(p+q)/2 a violation requires
    # p*a^2+q*b^2+alpha*ab+e/alpha>3/4.
    p=(12-12//w[sub])[:,None]; q=(12-12//w[sub^allv])[:,None]
    for c in (24,27,30,32,34,36,38,40,42,44,46,48):
        valid=(c>=2*(p+q)).ravel()
        R=8*c*(p*SS+q*TT)+c*c*ST+2304*A[ii,jj]*ST-72*c
        fixed.extend(primitive(R[valid]))
    # At a full-support violating point, padding the correction of any
    # proper core by zero must also fail.
    for s0,ss in ((sub,SS),(sub^allv,TT)):
        p=(12-12//w[s0])[:,None]
        fixed.extend(primitive(p*p*ss+144*A[ii,jj]*(1-ss)-81))
    return A,M,np.array(fixed),k

def polars(A,path):
    P=[*I,*(J-4*I)]
    for i in range(n):
        for a,b in ((0,1),(1,8),(1,4)):
            P.append(primitive(16*(b-a)**2*A[i]-9*b*b*I[i]-9*b*(b-2*a)*J))
    m=len(P)
    for s,k,sgn in path:
        U=((s>>np.arange(n))&1)
        P.append(primitive(sgn*(64*U-k*J)))
    P=np.array(P); u,v=np.tril_indices(len(P))
    R=primitive(P[u][:,ii]*P[v][:,jj]+P[v][:,ii]*P[u][:,jj])
    C=8*((J-I)[:,ii]*A[:,jj]+A[:,ii]*(J-I)[:,jj])-9
    return np.vstack([C,R]),np.r_[np.ones(n,bool),(u<m)&(v<m)]

def gramcut(A,M,W):
    # For any PSD K and t_i>0, row Cauchy and diag(X^2)=x give
    # 2 sqrt(F) <= sum_i x_i [t_i+sum_j x_j r_ij/t_i],
    # r_ij=max_allowed(Aij+Kij)^2. Fix rational K,t after fitting.
    inv=np.ones(n); out=[]
    for rep in range(2):
        wt=W*(inv[:,None]+inv)/2
        rho=max(.001,2*np.sqrt(np.mean(wt**2)))
        P=rho/(rho+2*wt)
        Z=np.zeros((n,n)); U=Z.copy()
        for _ in range(65):
            t=P*(Z-U); t1=t+P-1
            T=np.where(M,t1,np.where(A,np.minimum(t,np.maximum(t1,-.5)),t))
            ev,V=np.linalg.eigh(T+U)
            Z=(V*np.maximum(ev,0))@V.T
            U+=T-Z
        q=128; H=np.rint(q*V*np.sqrt(np.maximum(ev,0))).astype(np.int64)
        K=H@H.T
        assert np.max(abs(K))+q*q<40_000_000
        r=np.where(M,(K+q*q*A)**2,np.maximum(K*K,(K+q*q*A)**2))
        mean=(W*r).sum(1)/np.maximum(W.sum(1),1e-30)/q**4
        arg=np.argmin(Ts[:,None]+Vs[:,None]*mean,axis=0)
        t=Ts[arg]; v=Vs[arg]; inv=v/120
        out.append(primitive((t[ii]+t[jj]-360)*q**4+(v[ii]+v[jj])*r[ii,jj]))
    return out

def exact_dual(R,sc,st,y):
    ix=np.flatnonzero(y>1e-11)
    if not len(ix): return None
    ys=[Q(round(float(y[i])*(1<<42)),int(sc[i])*(1<<42)) for i in ix]
    l=math.lcm(*(z.denominator for z in ys))
    u=np.array([z.numerator*(l//z.denominator) for z in ys],dtype=object)
    T=R[ix].astype(object)
    def test(u):
        if min(u)<0 or not any(u): return False
        c=u@T
        return max(c)<=0 and (min(c)<0 or np.any((u>0)&st[ix]))
    if test(u): return ("rounded",len(ix))
    # On a feasible equality face a dual with maximum coefficient zero
    # often requires exact ratios; do not mistake a rounding miss for
    # failure of the cell. Reconstruct the active dual's nullspace over Z.
    co=(y[ix]/sc[ix])@R[ix]
    zero=np.flatnonzero(abs(co)<2e-8)
    if not len(zero): return None
    B=DomainMatrix.from_list([[int(v) for v in row] for row in R[ix][:,zero].T],ZZ)
    basis=B.nullspace().to_list()
    if not basis: return None
    N=np.array([[int(v) for v in row] for row in basis],dtype=object)
    if len(N)==1:
        v=N[0] if sum(N[0])>0 else -N[0]
    else:
        piv=[next((j for j in range(len(ix)) if row[j] and
                   sum(bool(z) for z in N[:,j])==1),None) for row in N]
        if None in piv: return None
        coeff=[Q(int(u[j]),int(N[i,j])) for i,j in enumerate(piv)]
        l=math.lcm(*(z.denominator for z in coeff))
        v=np.array([z.numerator*(l//z.denominator) for z in coeff],dtype=object)@N
    return ("nullspace",len(ix)) if test(v) else None

def solve(A,M,F,path,G0,limit):
    P,ps=polars(A,path)
    R0=np.vstack([P,F])
    sc=np.max(abs(R0),axis=1); keep=sc>0
    assert np.all(keep[:len(P)])
    st0=np.r_[ps,np.ones(len(F),bool)][keep]
    R0=R0[keep]; f=R0/sc[keep,None]
    used=np.zeros(len(R0),bool); used[:n]=True; used[len(P)]=True
    G=list(G0) or gramcut(A,M,np.ones((n,n))/n**2)
    sq=[]
    for it in range(limit):
        R=np.vstack([R0[used],*G,*sq]); sc1=np.max(abs(R),axis=1)
        st=np.r_[st0[used],np.ones(len(G),bool),np.zeros(len(sq),bool)]
        lp=linprog(np.r_[np.zeros(d),-1.],A_ub=np.c_[-R/sc1[:,None],st.astype(float)],
                   b_ub=np.zeros(len(R)),A_eq=[np.r_[np.ones(d),0]],b_eq=[1.],
                   bounds=[(0,None)]*d+[(None,None)],method="highs-ds")
        assert lp.success,lp.message
        v=np.maximum(0,lp.x[:-1]); t=lp.x[-1]
        W=np.zeros((n,n)); W[ii,jj]=W[jj,ii]=v/(1+off.astype(int))
        if t<1e-8:
            cert=exact_dual(R,sc1,st,np.maximum(-lp.ineqlin.marginals,0))
            if cert is not None: return True,G,W,(it+1,cert)
        val=f@v-t*st0
        # Separate each family independently to avoid near-duplicate cuts
        # crowded into the same group of subset budgets.
        for start,end,cap in ((0,len(P),32),(len(P),len(R0),24)):
            ids=np.flatnonzero((~used[start:end])&(val[start:end]<1e-9))+start
            used[ids[np.argsort(val[ids],kind="stable")[:cap]]]=True
        ev,V=np.linalg.eigh(W)
        for k in np.flatnonzero(ev < -1e-6)[:5]:
            a=np.rint(128*V[:,k]).astype(np.int64)
            sq.append(primitive(a[ii]*a[jj]))
        for g in gramcut(A,M,W):
            if not any(np.array_equal(g,h) for h in G): G.append(g)
    return False,G,W,(limit,round(float(t),8))

def split(W,path):
    x=W.sum(1); means=S@x
    var=np.einsum("ij,ij->i",S@W,S)-means**2
    size=S.sum(1); lo=np.maximum(0,64-16*(n-size)); hi=np.minimum(64,16*size)
    for s,k,sgn in path:
        if sgn>0: lo[sub==s]=np.maximum(lo[sub==s],k)
        else: hi[sub==s]=np.minimum(hi[sub==s],k)
    val=(np.maximum(var,0)+.0001*((hi-lo)/64)**2)/np.minimum(size,n-size)**.85
    val[hi-lo<2]=-1
    i=int(val.argmax())
    return int(sub[i]),int(np.clip(np.rint(64*means[i]),lo[i]+1,hi[i]-1))

start=time.monotonic(); done=[]; open_nodes=[]
for h in masks:
    if time.monotonic()-start>242: break
    A,M,F,k=prepare(h)
    ok,G,W,c=solve(A,M,F,(),[],26)
    print("root",h,"fractional k",k,"closed",ok,"rounds/cert",c,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if ok: done.append(h)
    else: open_nodes.append((h,A,M,G,W))
for h,A,M,G,W in open_nodes:
    if time.monotonic()-start>250: break
    _,_,F,_=prepare(h)
    s,k=split(W,()); stack=[(((s,k,sgn),),G) for sgn in (-1,1)]
    nodes=0
    while stack and nodes<24 and time.monotonic()-start<258:
        path,g=stack.pop(); ok,g2,w,c=solve(A,M,F,path,g,18); nodes+=1
        if not ok:
            s,k=split(w,path)
            stack.extend((path+((s,k,sgn),),g2) for sgn in (-1,1))
    if not stack: done.append(h)
    print("split",h,"nodes",nodes,"pending",len(stack),flush=True)
print("newly closed:",len(done)," ".join(done))
print("still open:",len(masks)-len(done)," ".join(h for h in masks if h not in done))
```
