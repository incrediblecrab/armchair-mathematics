```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
from itertools import combinations as C, permutations, product
from math import comb, lcm, gcd
from fractions import Fraction as F
import time, hashlib
import numpy as np
import sympy as S
from scipy import sparse
from scipy.optimize import linprog

start=time.monotonic()
def canon(g):
    def rec(P):
        while True:
            ms=[sum(1<<j for j in c) for c in P]
            Q=[]
            for c in P:
                b={}
                for i in c:
                    b.setdefault(tuple((g[i]&m).bit_count() for m in ms),[]).append(i)
                Q.extend(b[k] for k in sorted(b))
            if len(Q)==len(P): break
            P=Q
        for j,c in enumerate(P):
            if len(c)<2: continue
            reps=[]
            for x in c:
                if all((g[x]^g[z]) & ~((1<<x)|(1<<z)) for z in reps): reps.append(x)
            if len(reps)>1:
                return min(rec(P[:j]+[[x],[z for z in c if z!=x]]+P[j+1:]) for x in reps)
        p=sum(P,[])
        return tuple(sum(((g[i]>>z)&1)<<j for j,z in enumerate(p)) for i in p)
    return rec([list(range(len(g)))])
gs=[(0,)]
for n in range(1,8):
    out=set()
    for g in gs:
        ts=[sum(1<<i for i in c) for c in C(range(n),3)
            if all(g[i]>>j&1 for i,j in C(c,2))]
        for m in range(1<<n):
            if not any(t&m==t for t in ts):
                out.add(canon(tuple(q+(((m>>i)&1)<<n) for i,q in enumerate(g))+(m,)))
    gs=sorted(out)

edges=list(C(range(8),2)); ix={e:i for i,e in enumerate(edges)}
def pos(i,j): return ix[min(i,j),max(i,j)]
A=np.array([sum(((g[i]>>j)&1)<<k for k,(i,j) in enumerate(edges)) for g in gs],np.uint32)
ng=len(gs)
tight=np.array([all((g[i]>>j)&1 or g[i]==g[j] for i,j in edges) for g in gs])
counts=np.zeros((ng,9),np.int64); tot=[1]*9
for k in range(2,9):
    mm=[]
    for c in C(range(8),k):
        if k==2: mm.append(1<<pos(*c)); continue
        for tail in permutations(c[1:]):
            if tail[0]>tail[-1]: continue
            h=(c[0],)+tail
            mm.append(sum(1<<pos(h[j-1],h[j]) for j in range(k)))
    M=np.array(mm,np.uint32); tot[k]=len(M)
    for j in range(0,ng,128):
        counts[j:j+128,k]=((A[j:j+128,None]&M)==M).sum(axis=1)

e5=list(C(range(5),2)); i5={e:i for i,e in enumerate(e5)}
bad=[sum(1<<i5[e] for e in C(c,2)) for c in C(range(5),4)]
def rel(m,p):
    return sum(((m>>i5[tuple(sorted((p[x],p[z])))])&1)<<i for i,(x,z) in enumerate(e5))
cm=[min(rel(m,(0,1)+p) for p in permutations((2,3,4))) if not any(m&t==t for t in bad)
    else -1 for m in range(1024)]
flags=sorted(set(cm)-{-1},key=lambda m:(m&1,m))
fi={m:i for i,m in enumerate(flags)}; lu=np.array([fi.get(m,-1) for m in cm])
nf=len(flags); split=sum(not(m&1) for m in flags)
cc=[]
for x,z in permutations(range(8),2):
    rem=set(range(8))-{x,z}; V={}
    for t in C(sorted(rem),3):
        p=(x,z)+t
        V[t]=lu[sum((((A>>pos(p[i],p[j]))&1)<<k) for k,(i,j) in enumerate(e5))]
    cc.extend((v*nf+V[tuple(sorted(rem-set(t)))]).astype(np.int32) for t,v in V.items())
code=np.array(cc).T.copy(); den=code.shape[1]
P=sparse.csr_matrix((np.ones(code.size,np.int32),code.ravel(),
                     np.arange(ng+1,dtype=np.int32)*den),shape=(ng,nf*nf))
P.sum_duplicates(); del cc,code
v=np.zeros(nf,np.int64)
for b in (0,1):
    for ex in product(range(3),repeat=3):
        c=(0,b)+ex
        v[lu[sum(int(c[i]!=c[j])<<k for k,(i,j) in enumerate(e5))]]+=1
assert (ng,split,nf-split,den,int(tight.sum()))==(6431,113,104,1120,10)

y,t=S.symbols('y t')
def check_majorant(a):
    H=(1+y)**2*(S.Rational(1,9)+(y-2)*sum(z*y**j for j,z in enumerate(a)))
    mins=[]
    for neg,lo,hi in [(True,S.Rational(-3,2),0),(False,0,2)]:
        g=S.cancel(H/(1+y)**2 if neg else (H-1)/(2-y))
        d=int(S.degree(g,y)); bs=[]
        for j in range(8):
            l=lo+S.Rational(j,8)*(hi-lo); r=lo+S.Rational(j+1,8)*(hi-lo)
            pp=S.Poly(g.subs(y,l+(r-l)*t),t)
            bs.extend(sum(pp.nth(h)*S.Rational(comb(i,h),comb(d,h)) for h in range(i+1))
                      for i in range(d+1))
        mins.append(min(bs))
    print("interval-SOS minimum Bernstein coefficients",mins,flush=True)
    return H if min(mins)>=0 else None

# First try fixing all four coefficients, so exactification only has to
# preserve linear equalities in the rational flag-square multipliers.
for a in [tuple(F(i,45) for i in (-20,10,3,-2)),
          (F(-889,2000),F(9,40),F(27,400),F(-9,200)),
          tuple(map(F,("-0.44445445","0.22503125","0.06727415","-0.04478619")))]:
    H=check_majorant(a)
    if H is not None: break
assert H is not None
print("fixed f(y) =",S.factor(y*y*H),flush=True)
poly=S.Poly(y*y*H,y)
cc=[F(poly.nth(k))*F(3**k,tot[k]) for k in range(9)]
L=lcm(*(c.denominator for c in cc))
Rint=4*L-counts@np.array([int(L*z) for z in cc],dtype=object)
target=np.array([float(F(int(z),L)) for z in Rint])-1e-4*(~tight)
W=np.flatnonzero(tight)
cols=np.empty((ng,0)); dirs=[]; scales=[]
for it in range(200):
    nc=len(dirs)
    lp=linprog([1]+[0]*nc,A_ub=np.c_[-np.ones(len(W)),cols[W]],
               b_ub=target[W],bounds=(0,None),method="highs-ds",
               options={"dual_feasibility_tolerance":1e-8,"primal_feasibility_tolerance":1e-8})
    assert lp.success,lp.message
    delta=lp.x[0]; x=lp.x[1:]
    slack=target+delta-cols@x
    if it%10==0 or (delta<1e-8 and slack.min()>-1e-7):
        print("iteration",it,"delta",delta,"worst",slack.min(),"active columns",sum(x>1e-11),flush=True)
    if delta<1e-8 and slack.min()>-1e-7: break
    if time.monotonic()-start>235:
        print("time limit before exactification"); break
    mu=np.zeros(ng); mu[W]=-lp.ineqlin.marginals
    active=W[(mu[W]>1e-9)|(slack[W]<5e-6)|tight[W]]
    if len(W)>750: W=np.union1d(active,np.argsort(slack)[:180])
    viol=np.flatnonzero(slack < -2e-8)
    if len(viol): W=np.union1d(W,viol[np.argsort(slack[viol])[:55]])
    more=[]
    if delta>1e-8 or not len(viol):
        D=np.asarray(P.T@mu).reshape(nf,nf)/den
        for sl in (slice(0,split),slice(split,nf)):
            w=v[sl]; proj=np.eye(len(w))-np.outer(w,w)/(w@w)
            M=proj@D[sl,sl]@proj
            vals,Z=np.linalg.eigh((M+M.T)/2)
            for j in range(min(9,len(vals))):
                if vals[j]>-3e-9: break
                f=np.zeros(nf,np.int64)
                u=np.rint(3000*(proj@Z[:,j])).astype(np.int64)
                u[np.flatnonzero(w==1)[0]]-=u@w; f[sl]=u
                assert f@v==0
                q=P@np.outer(f,f).ravel()
                m=int(np.max(np.abs(q)))
                if m:
                    dirs.append(f); scales.append(m); more.append(q/m)
        if more: cols=np.column_stack([cols]+more)
    if not more and not len(viol): print("stalled"); break
    if len(dirs)>280:
        keep=np.unique(np.r_[np.flatnonzero(x>1e-10),np.arange(max(0,nc-55),len(dirs))])
        cols=cols[:,keep]; dirs=[dirs[i] for i in keep]; scales=[scales[i] for i in keep]

if delta<1e-8 and slack.min()>-1e-7:
    keep=sorted(np.flatnonzero(x>1e-13),key=lambda j:-x[j])
    U=np.array([dirs[j] for j in keep])
    Q=np.column_stack([P@np.outer(f,f).ravel() for f in U])
    approx=[F(float(x[j]))/scales[j] for j in keep]
    # Enforce Q_tight * weights = Rint_tight / L, not rounded variants.
    M=S.Matrix(Q[tight].tolist())
    piv=list(M.rref()[1])
    rhs=S.Matrix([S.Rational(int(z),L) for z in Rint[tight]])
    for decimals in (16,20,24,28):
        z=[S.Rational(round(w*10**decimals),10**decimals) for w in approx]
        corr=M[:,piv].gauss_jordan_solve(rhs-M*S.Matrix(z))[0]
        for j,b in zip(piv,corr): z[j]+=b
        if min(z)<0: continue
        N=lcm(L,*(int(w.q) for w in z))
        zi=np.array([int(w*N) for w in z],dtype=object)
        residual=Rint*(N//L)-Q.astype(object)@zi
        if min(residual)>=0: break
    assert min(z)>=0 and min(residual)>=0 and max(residual[tight])==0
    assert min(residual[~tight])>0
    print("EXACT FLAG CERTIFICATE VERIFIED",flush=True)
    print("directions",len(z),"tight rank",len(piv),"decimal rounding",decimals)
    print("common denominator",N)
    print("minimum positive residual / denominator",F(int(min(residual[~tight])),N))
    print("zeros",int(sum(residual==0)),"minimum positive square multiplier",min(z))
    print("weighted residual identity: 4-tr(f) = positive induced-density combination",
          "+ sum_j (1120*z_j) E[conditional_flag_mean(U_j)^2]")
    data="\n".join(str(w)+":"+",".join(map(str,f)) for w,f in zip(z,U))
    print("SHA256 of rational directions and weights",hashlib.sha256(data.encode()).hexdigest())
```
