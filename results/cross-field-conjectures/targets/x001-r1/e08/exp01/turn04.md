```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import itertools, math
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

D, G = 60, 2**40
def det(X):
    if X.shape[1] == 1: return X[:,0,0]
    return sum((-1)**j*X[:,0,j]*det(np.delete(X[:,1:,:],j,axis=2))
               for j in range(X.shape[2]))
def arrangement(n):
    p = n-1
    N = np.array(list(itertools.product((0,1),repeat=p))[1:],dtype=np.int64)
    X = N[np.array(list(itertools.combinations(range(len(N)),p-1)))]
    Y = np.column_stack([(-1)**j*det(np.delete(X,j,axis=2)) for j in range(p)])
    Y = np.column_stack((Y,-Y.sum(axis=1)))
    Y = Y[np.any(Y,axis=1)]
    Y //= np.gcd.reduce(np.abs(Y),axis=1)[:,None]
    Y *= np.sign(Y[np.arange(len(Y)),np.argmax(Y!=0,axis=1)])[:,None]
    H = np.unique(Y,axis=0)
    S = np.array([(1,)+s for s in itertools.product((-1,1),repeat=p)])
    return S,H,np.abs(S@H.T)
arr = {n:arrangement(n) for n in range(3,7)}
sizes = [(3,3),(3,4),(4,4),(3,5),(4,5),(5,5),(3,6),(4,6),(5,6),(6,6)]
rng = np.random.default_rng(20261204)
def slopes(n,typ,side):
    pool = np.array([-180,-150,-120,-90,-80,-60,-45,-40,-30,-24,-20,-15,0,
                     15,20,24,30,40,45,60,80,90,120,150,180])
    if typ==3: return np.sort(rng.choice(pool[pool!=0],n,replace=False))
    lead = ([-60,0,60] if typ==0 else [-30,0,120] if side==0 else
            [-180,0,20] if typ==1 else [-90,0,40])
    a = np.r_[lead,rng.choice(np.setdiff1d(pool,lead),n-3,replace=False)]
    if typ==2: a += rng.choice([-2,-1,1,2],n)
    return np.sort(a)
cases = [(slopes(n,k,0),slopes(m,k,1)) for k in range(4) for n,m in sizes]

def side(A,H,t):
    a = [F(int(x),D) for x in A]
    g = [x*x/(2*(1+(t*x/2)**2)) for x in a]
    q = [x/(1+(t*x/2)**2) for x in a]
    den = math.lcm(*(x.denominator for x in g+q))
    X = H @ np.array([int(x*den) for x in g],dtype=object)
    Y = H @ np.array([int(x*den) for x in q],dtype=object)
    Z = [(int(x)**2+int(y)**2)*G**2 for x,y in zip(X,Y)]
    L = [math.isqrt(z)//den for z in Z]
    U = [l+(l*l*den*den!=z) for l,z in zip(L,Z)]
    return g,q,np.array(L,dtype=np.int64),np.array(U,dtype=np.int64)

def test(A,B,t,target):
    # Optimize (unnormalized projected score - 1)/t^2. At t=0 this
    # continuous extension is exactly K/2; no small-number subtraction.
    n,m = len(A),len(B)
    S,H,P = arr[n]; T,J,Q = arr[m]
    na,nb = len(S),len(T)
    E = (S[:,None,:,None]*T[None,:,None,:]).reshape(na*nb,n*m)
    E = np.vstack((E,-E))
    ra = np.tile(np.repeat(np.arange(na),nb),2)
    rb = np.tile(np.tile(np.arange(nb),na),2)
    g,a,al,au = side(A,H,t)
    h,b,bl,bu = side(B,J,t)
    rc = [-x-y+t*t*x*y+t*z*w for x,z in zip(g,a) for y,w in zip(h,b)]
    rl = np.array([math.floor(v*G) for v in rc],dtype=np.int64)
    ru = np.array([math.ceil(v*G) for v in rc],dtype=np.int64)
    I = np.flatnonzero(abs(H).sum(axis=1)==2)
    K = np.flatnonzero(abs(J).sum(axis=1)==2)
    while True:
        mat = np.column_stack((E,P[ra[:,None],I],Q[rb[:,None],K]))
        eq = np.r_[np.ones(n*m),np.zeros(len(I)+len(K))]
        c = np.r_[rl,au[I],bu[K]]/G
        r = linprog(-c,A_ub=mat,b_ub=np.ones(len(mat)),A_eq=eq[None,:],b_eq=[1],
                    bounds=[(None,None)]*(n*m)+[(0,None)]*(len(c)-n*m),
                    method="highs-ds",options={"dual_feasibility_tolerance":1e-10,
                                                "primal_feasibility_tolerance":1e-10})
        assert r.success,r.message
        y = -r.ineqlin.marginals
        va = au/G-np.bincount(ra,weights=y)@P
        vb = bu/G-np.bincount(rb,weights=y)@Q
        va[I] = -np.inf; vb[K] = -np.inf
        ia = np.flatnonzero(va>5e-11); ib = np.flatnonzero(vb>5e-11)
        if not len(ia)+len(ib): break
        I = np.r_[I,ia[np.argsort(-va[ia])[:20]]]
        K = np.r_[K,ib[np.argsort(-vb[ib])[:20]]]
    Y = np.maximum(0,np.rint(y*G).astype(np.int64))
    eta = round(-r.eqlin.marginals[0]*G)
    assert int(Y.sum()) < 2**55 and Y.min()>=0 and np.abs(H).sum(axis=1).max()<64
    fit = E.T@Y+eta
    rr = np.maximum(abs(fit-rl),abs(fit-ru))
    ya = np.zeros(na,dtype=np.int64); np.add.at(ya,ra,Y)
    yb = np.zeros(nb,dtype=np.int64); np.add.at(yb,rb,Y)
    dr = max(0,int(np.max(au-ya@P)),int(np.max(bu-yb@Q)))
    # Exact residual payment: |R_ij|<=1, sum(lambda)+sum(mu)<=1.
    upper = F(sum(map(int,Y))+eta+sum(map(int,rr))+dr,G)
    fr = [F(float(x)).limit_denominator(10000) for x in r.x]
    den = math.lcm(*(x.denominator for x in fr))
    assert den <= 10**6, ("unrecovered primal",den)
    x = np.array([int(v*den) for v in fr],dtype=np.int64)
    R = x[:n*m].reshape(n,m); l=x[n*m:n*m+len(I)]; u=x[n*m+len(I):]
    assert min(l)>=0 and min(u)>=0 and R.sum()==den
    assert (np.abs(S@R@T.T)+(P[:,I]@l)[:,None]+(Q[:,K]@u)[None,:]).max()==den
    lower = (sum(v*int(e) for v,e in zip(rc,R.ravel()))
             +F(sum(int(v)*int(e) for v,e in zip(al[I],l))
                +sum(int(v)*int(e) for v,e in zip(bl[K],u)),G))/den
    assert lower<=upper
    def chsh(R,l,u,H):
        if np.any(u) or np.count_nonzero(l)!=1: return False
        j = np.flatnonzero(np.any(R!=0,axis=0))
        v = l@H
        return (len(j)==1 and np.array_equal(R[:,j[0]],abs(v))
                and np.count_nonzero(v)==2 and max(v)==-min(v) and 2*max(v)==den)
    block = chsh(R,l,u,H[I]) or chsh(R.T,u,l,J[K])
    if lower>target:
        print("EXCESS",A.tolist(),B.tolist(),"t",t,"den",den,"R",R.tolist(),
              "B",[(H[i].tolist(),int(e)) for i,e in zip(I,l) if e],
              "C",[(J[k].tolist(),int(e)) for k,e in zip(K,u) if e],
              "certified scaled excess",lower-target,flush=True)
    return lower-target,upper-target,block

exceptions=[]
for i,(A,B) in enumerate(cases):
    lo,hi,block=test(A,B,F(0),F(1,2))
    if not block: exceptions.append(i)
print("Quadratic rerun: exact padded half-CHSH primal except IDs",exceptions,flush=True)

# For each near tie include both signs, with t straddling the apparent
# quadratic/cubic crossover. Rational circle parametrization makes the
# comparison threshold exact: t=2q/(1-q^2), target=(1-q^2)/2.
for i in range(20,30):
    A,B = cases[i]
    ans=[]
    for d in (128,64,32,16,8,4):
        for s in (-1,1):
            q=F(s,d); t=2*q/(1-q*q)
            lo,hi,block=test(A,B,t,(1-q*q)/2)
            ans.append((hi,lo,t,block))
    hi,lo,t,_=max(ans,key=lambda row:row[0])
    print("case",i,"finite tests",len(ans),"certified strict deficits",sum(v[0]<0 for v in ans),
          "CHSH primals",sum(v[3] for v in ans),"closest upper endpoint at",str(t),
          "outward scaled-gap interval",str(lo),str(hi),flush=True)
```
