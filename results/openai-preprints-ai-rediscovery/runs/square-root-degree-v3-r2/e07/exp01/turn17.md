```python
from math import comb, prod
from itertools import product, combinations_with_replacement
from collections import Counter
import time
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack, block_diag

# Use the parity extension at EVERY translated origin.  H_d(x) is the
# level-d part of f evaluated at x.  The 9 shell counts around x are a
# four-dimensional integer profile.  No symmetry of f is imposed.
# In addition, products H_i H_j H_k have restricted Fourier support.
start=time.monotonic()
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,r,d):
    return sum((-1)**i*C(d,i)*C(n-d,r-i) for i in range(r+1))
def scaled(M):
    q=int(sp.ilcm(1,1,*(sp.denom(v) for v in M)))
    return np.array(q*M,dtype=np.int64),q
D=(1,3,5,7)
sz=np.array([C(16,j) for j in range(17)],dtype=np.int64)
T=sp.Matrix([[K(16,j,d) for d in D] for j in range(9)])
R=sp.Matrix([[1,0,0,0]]).col_join(T[:3,:]).inv()*sp.diag(sp.Rational(1,32),1,1,1)
E,q=scaled(T*R)
W,g=scaled(64*R)
counts=[]; vals=[]
# 32H1 is integral: fix a coordinate, take the odd lift of its 15-bit
# chart, and expand the chart's 0/1 indicator in ordinary bit monomials.
# A width-r monomial contributes (1-r)/2^r to the constant-plus-linear
# sum of the chart up to sign, with a factor 2 for conversion to signs.
# For r=7 the numerator 1-r is even. This applies after every translation.
# Use the unconditional layer bound |32H1|<=86, not the SDP results.
grid=np.array(list(product((-1,1),range(-16,17,2),range(-120,121,2))))
for k in range(-86,87):
    v=np.column_stack((np.full(len(grid),k),grid))
    sh=q*sz[:9]+v@E.T
    z=v@W.T
    ok=np.all((sh%(2*q)==0)&(sh>=0)&(sh<=2*q*sz[:9]),axis=1)&np.all(z%g==0,axis=1)
    counts.append(sh[ok]//(2*q)); vals.append(z[ok]//g)
B=np.concatenate(counts)
Z=np.concatenate(vals)  # 64 H_d(x)
print("translated shell profiles",len(Z),"coordinate ranges",
      list(zip(Z.min(axis=0).tolist(),Z.max(axis=0).tolist())),flush=True)

# For fixed x of weight a, the distance-r shell cuts known absolute layer b
# in C(a,i) C(16-a,r-i) points, b=a+r-2i. Thus the margins give individual
# sharp lower/upper bounds without assuming how f is arranged in that layer.
overlap=np.zeros((9,9,17),dtype=np.int64)
for a,r in product(range(9),repeat=2):
    for i in range(min(a,r)+1):
        overlap[a,r,a+r-2*i]=C(a,i)*C(16-a,r-i)

# Admissible Fourier levels of a product are sizes of symmetric differences.
# Conditioning on |x|=a, an absent level t forces the mean of
# K(16,t,a) times the product to vanish. Antipodality pairs layers a,16-a.
words=[]; cr=[]; mi=[]
for order in (1,2,3,4):
    for word in combinations_with_replacement(range(4),order):
        supp={0}
        for i in word:
            d=D[i]
            supp={u+d-2*v for u in supp for v in range(max(0,u+d-16),min(u,d)+1)}
        absent=[t for t in range(order%2,17,2) if t not in supp]
        if not absent: continue
        mi.extend([len(words)]*len(absent))
        words.append(word)
        for t in absent:
            c=np.array([int(sz[a])*(1 if a==8 else 2)*K(16,t,a) for a in range(9)])
            cr.append(c//np.gcd.reduce(c))
cr=np.array(cr);mi=np.array(mi)
F=[]
for w in words:
    assert prod(int(abs(Z[:,i]).max()) for i in w)<2**62
    F.append(np.prod(Z[:,w],axis=1,dtype=np.int64))
F=np.array(F)
print("joint observables",len(words),"vanishing radial components",len(cr),flush=True)

def check(k,n1,n2):
    key=np.array([k,-1,2*n1-16,2*n2-120])
    N0=(q*sz[:9]+E@key)//(2*q)
    A=W@key//g
    N=np.r_[N0,sz[9:]-N0[7::-1]]
    ix=[]
    for a in range(9):
        low=np.maximum(0,overlap[a]-(sz-N)).sum(axis=1)
        high=np.minimum(overlap[a],N).sum(axis=1)
        ok=np.all((B>=low)&(B<=high),axis=1)
        # Each H_d changes by a multiple of 1/32 on translation, since
        # 64 times every individual Fourier coefficient is integral.
        ok&=np.all((Z-A)%2==0,axis=1)
        if a==0: ok&=np.all(Z==A,axis=1)
        ix.append(np.flatnonzero(ok))
    if any(not len(i) for i in ix): return "empty translated layer",list(map(len,ix))

    # Obtain lower and upper bounds on each singleton weight from all
    # one-flip profiles. Every a-fold flip subtracts a sum of a such weights.
    ww=(A[0]-Z[ix[1],0])//2
    for a in range(2,9):
        w=(A[0]-Z[ix[a],0])//2
        ok=(w>=a*ww.min())&(w<=a*ww.max())&(
            A[0]-w>=(16-a)*ww.min())&(A[0]-w<=(16-a)*ww.max())
        ix[a]=ix[a][ok]
    if any(not len(i) for i in ix): return "empty after singleton bounds",list(map(len,ix))

    # Each layer has a simplex of probabilities on its translated shell
    # profiles. Use a restricted master; price all columns after each LP.
    # Retain exact integer observables for the final audit.
    ff=[np.ascontiguousarray(F[:,I]) for I in ix]
    scale=np.maximum(1,np.maximum.reduce(
        [abs(cr[:,a]).astype(float)*abs(f).max(axis=1)[mi] for a,f in enumerate(ff)]))
    ca=cr/scale[:,None]
    fl=[np.ascontiguousarray(f,dtype=float) for f in ff]
    rng=np.random.default_rng(202617)
    act=[list(map(int,rng.choice(len(I),min(24,len(I)),replace=False))) for I in ix]
    def audit(y):
        ratios=[float(v).as_integer_ratio() for v in y]
        den=max(q for _,q in ratios)
        z=[p*(den//q) for p,q in ratios]
        total=0
        for a,f in enumerate(ff):
            wt=[0]*len(words)
            for i,v in enumerate(z): wt[mi[i]]+=v*int(cr[i,a])
            active=[i for i,v in enumerate(wt) if v]
            if active:
                val=np.array([wt[i] for i in active],dtype=object)@f[active]
                total+=int(val.min())
        return total>0

    for it in range(100):
        if time.monotonic()-start>242: return "budget",(it,list(map(len,ix)))
        mat=csr_matrix(np.column_stack([ca[:,a,None]*f[:,I][mi]
                                       for a,(f,I) in enumerate(zip(fl,act))]))
        n=mat.shape[1]
        Q=hstack((vstack((mat,-mat)),-np.ones((2*len(cr),1))),format="csr")
        norm=hstack((block_diag([csr_matrix(np.ones((1,len(I)))) for I in act]),
                     csr_matrix((9,1))),format="csr")
        r=linprog(np.r_[np.zeros(n),1],A_ub=Q,b_ub=np.zeros(2*len(cr)),A_eq=norm,
                  b_eq=np.ones(9),bounds=(0,None),method="highs")
        if not r.success: return "LP inconclusive",(it,r.message)
        if r.fun<=2e-10: return "not excluded",(it,list(map(len,ix)))
        y=(r.ineqlin.marginals[len(cr):]-r.ineqlin.marginals[:len(cr)])/scale
        added=0;lower=0
        for a,(f,I) in enumerate(zip(fl,act)):
            w=np.bincount(mi,weights=y*cr[:,a],minlength=len(words))
            p=np.einsum("i,ij->j",w,f)
            lower+=p.min()
            worst=min(p[I]);p[I]=np.inf
            new=[int(h) for h in np.argsort(p)[:12] if p[h]<worst-1e-14]
            I.extend(new);added+=len(new)
        if lower>1e-12 and audit(y): return "exactly excluded",(it,list(map(len,ix)))
        if not added: return "no verified separation",(it,lower)
    return "round cap",list(map(len,ix))

profiles=[(85,15,n) for n in range(114,120)]+[(85,16,n) for n in range(116,121)]
stats=Counter()
for pr in profiles:
    status,detail=check(*pr);stats[status]+=1
    print(pr,status,detail,"elapsed",round(time.monotonic()-start,1),flush=True)
    if status=="budget": break
print("unrestricted translated-shell results",dict(stats),"unprocessed",len(profiles)-sum(stats.values()))
```
