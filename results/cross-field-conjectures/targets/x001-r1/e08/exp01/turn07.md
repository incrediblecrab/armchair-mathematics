```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import itertools, math
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog

# Resolve the 20 strict cases to exact radical optima, rather than just intervals.
D,V = 60,2**20
G = D*D*V
def minors(x):
    if x.shape[1]==1: return x[:,0,0]
    return sum((-1)**j*x[:,0,j]*minors(np.delete(x[:,1:,:],j,axis=2))
               for j in range(x.shape[2]))
def setup(n):
    p=n-1
    N=np.array(list(itertools.product((0,1),repeat=p))[1:])
    x=N[np.array(list(itertools.combinations(range(len(N)),p-1)))]
    h=np.column_stack([(-1)**j*minors(np.delete(x,j,axis=2)) for j in range(p)])
    h=np.column_stack((h,-h.sum(axis=1)))
    h=h[np.any(h,axis=1)]
    h//=np.gcd.reduce(abs(h),axis=1)[:,None]
    h*=np.sign(h[np.arange(len(h)),np.argmax(h!=0,axis=1)])[:,None]
    h=np.unique(h,axis=0)
    s=np.array([(1,)+z for z in itertools.product((-1,1),repeat=p)])
    return s,h,abs(s@h.T)
arr={n:setup(n) for n in range(3,7)}
sizes=[(3,3),(3,4),(4,4),(3,5),(4,5),(5,5),(3,6),(4,6),(5,6),(6,6)]
rng=np.random.default_rng(20261204)
def slopes(n,typ,side):
    pool=np.array([-180,-150,-120,-90,-80,-60,-45,-40,-30,-24,-20,-15,0,
                   15,20,24,30,40,45,60,80,90,120,150,180])
    if typ==3: return np.sort(rng.choice(pool[pool!=0],n,replace=False))
    lead=([-60,0,60] if typ==0 else [-30,0,120] if side==0 else
          [-180,0,20] if typ==1 else [-90,0,40])
    a=np.r_[lead,rng.choice(np.setdiff1d(pool,lead),n-3,replace=False)]
    if typ==2: a+=rng.choice([-2,-1,1,2],n)
    return np.sort(a)
cases=[(slopes(n,k,0),slopes(m,k,1)) for k in range(4) for n,m in sizes]

def side(a,h):
    q=(h@(a*a))**2+(2*D*(h@a))**2
    fl=np.array([math.isqrt(int(z)*V*V) for z in q])
    ce=fl+np.array([int(f)**2!=int(z)*V*V for f,z in zip(fl,q)])
    return q,fl,ce

def exact(A,B):
    n,m=len(A),len(B)
    S,H,P=arr[n]; T,J,Q=arr[m]
    na,nb=len(S),len(T)
    E=(S[:,None,:,None]*T[None,:,None,:]).reshape(na*nb,n*m)
    E=np.vstack((E,-E))
    ra=np.tile(np.repeat(np.arange(na),nb),2)
    rb=np.tile(np.tile(np.arange(nb),na),2)
    qa,la,ua=side(A,H); qb,lb,ub=side(B,J)
    I0=np.flatnonzero(abs(H).sum(axis=1)==2)
    K0=np.flatnonzero(abs(J).sum(axis=1)==2)
    rc=(-(A[:,None]**2+B[None,:]**2)*V).ravel()
    opts=[]
    for sideid,(a,b,h,rad,indices) in enumerate(((A,B,H,qa,I0),(B,A,J,qb,K0))):
        for i in indices:
            p,q=np.flatnonzero(h[i])
            j=np.argmin(b*b)
            z=int(a[p]**2+a[q]**2+2*b[j]**2)
            v=(math.sqrt(int(rad[i]))-z)/(2*D*D)
            opts.append((v,sideid,i,int(rad[i]),z,int(a[p]),int(a[q]),int(b[j])))
    opts.sort(reverse=True)
    for val,u,index,rad,z,p,q,b in opts:
        if val<opts[0][0]-1e-10: break
        ca,cb=ua.copy(),ub.copy()
        (ca,cb)[u][index]=(la,lb)[u][index]
        # Only the winning pair ray is rounded DOWN. Every feasible solution
        # has weight <=1/2 on it (choose opposite signs on its two indices).
        # Thus a proxy optimum attained at weight 1/2 is a true optimum.
        target2=int((ca,cb)[u][index])-z*V
        I,K=I0.copy(),K0.copy()
        while True:
            M=np.column_stack((E,P[ra[:,None],I],Q[rb[:,None],K]))
            eq=np.r_[np.ones(n*m,dtype=int),np.zeros(len(I)+len(K),dtype=int)]
            c=np.r_[rc,ca[I],cb[K]]
            r=linprog(-c/G,A_ub=M,b_ub=np.ones(len(M)),A_eq=eq[None,:],b_eq=[1],
                      bounds=[(None,None)]*(n*m)+[(0,None)]*(len(c)-n*m),
                      method="highs-ds",options={"dual_feasibility_tolerance":1e-10,
                                                "primal_feasibility_tolerance":1e-10})
            assert r.success,r.message
            y=-r.ineqlin.marginals
            va=ca/G-np.bincount(ra,weights=y)@P
            vb=cb/G-np.bincount(rb,weights=y)@Q
            va[I]=-np.inf; vb[K]=-np.inf
            ia=np.flatnonzero(va>5e-11); ib=np.flatnonzero(vb>5e-11)
            if not len(ia)+len(ib): break
            I=np.r_[I,ia[np.argsort(-va[ia])[:24]]]
            K=np.r_[K,ib[np.argsort(-vb[ib])[:24]]]
        supp=np.flatnonzero(y>1e-12)
        w=np.r_[y[supp],-r.eqlin.marginals[0]]
        def verify(sol):
            den=math.lcm(*(x.denominator for x in sol))
            zz=np.array([int(x*den) for x in sol],dtype=object)
            yy,e=zz[:-1],zz[-1]
            return (min(yy,default=0)>=0 and 2*(sum(yy)+e)==target2*den
                    and np.all(E[supp].T@yy+e==rc.astype(object)*den)
                    and np.all(P[ra[supp]].T@yy>=ca.astype(object)*den)
                    and np.all(Q[rb[supp]].T@yy>=cb.astype(object)*den))
        ok=any(verify([F(float(x*G)).limit_denominator(lim) for x in w])
               for lim in (256,8192,10**6))
        if not ok:
            lhs=np.column_stack((M[supp].T,eq))
            it=np.r_[np.arange(n*m),np.flatnonzero(abs(lhs@w-c/G)[n*m:]<3e-10)+n*m]
            L=np.vstack((2*np.ones(len(w),dtype=int),lhs[it]))
            rhs=np.r_[target2,c[it]]
            _,tri,piv=qr(L.T.astype(float),mode="economic",pivoting=True)
            rank=np.count_nonzero(abs(np.diag(tri))>1e-9)
            if rank==len(w):
                rows=piv[:rank]
                num,den=sp.Matrix(L[rows].tolist()).to_DM().solve_den(
                    sp.Matrix(rhs[rows].tolist()).to_DM())
                ok=verify([F(int(x),int(den)) for x in num.to_Matrix()])
        if ok:
            assert rad < (2*D*D+z)**2
            value=(sp.sqrt(rad)-z)/(2*D*D)
            return "exact global K",str(value),"pair side","BA"[1-u],"p,q,b times 60",(p,q,b)
    return "only previous rigorous interval"
for i in range(20,40):
    print(i,exact(*cases[i]),flush=True)
```
