```python
from math import comb, lcm, sqrt
from fractions import Fraction
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Necessary scalar bounds for an oriented fair restriction:
# v |sum D_i| + u |2 mean - 1| <= cap[k,u,v]/2^k.
# Derive these independently of the logged quintic theorem.
UV=((0,1),(1,2),(1,1),(2,1))
cap={}
def profiles(n):
    J=(0,1,2,n-2,n-1,n)
    rows=[]
    for k in range(n+1):
        row=[]
        for i in J:
            a=Fraction(comb(n,k),comb(n,i))
            for j in J:
                if i!=j: a*=Fraction(k-j,i-j)
            row.append(a)
        rows.append(row)
    den=lcm(*(c.denominator for row in rows for c in row))
    M=np.array([[int(c*den) for c in row] for row in rows],dtype=np.int64)
    uv=np.indices((comb(n,2)+1,)*2).reshape(2,-1).T
    mid=uv@M[:,2:4].T
    hi=den*np.array([comb(n,k) for k in range(n+1)])
    out=[]
    for a,b,c,d in product(range(2),range(n+1),range(n+1),range(2)):
        y=mid+(a*M[:,0]+b*M[:,1]+c*M[:,4]+d*M[:,5])
        ok=np.all((y>=0)&(y<=hi)&(y%den==0),axis=1)
        if ok.any(): out.append(y[ok]//den)
    return np.vstack(out)

for n in range(6,13):
    N=profiles(n)
    den=lcm(*(comb(n,j) for j in range(n+1)))
    for r in range(6,n):
        for j in range(n-r+1):
            # Average restriction fixing j ones and n-r-j zeros.
            W=np.array([comb(r,l)*(den//comb(n,l+j)) for l in range(r+1)])
            Y=N[:,j:j+r+1]
            T=np.abs(Y@(2*(2*np.arange(r+1)-r)*W))
            S=np.abs(2*(Y@W)-(1<<r)*den)
            ok=np.ones(len(N),dtype=bool)
            for u,v in UV: ok &= v*T+u*S<=den*cap[r,u,v]
            N=N[ok]
    T=np.abs(N@(2*(2*np.arange(n+1)-n)))
    S=np.abs(2*N.sum(1)-(1<<n))
    for u,v in UV: cap[n,u,v]=int((v*T+u*S).max())
    print(n,'surviving profiles',len(N),'caps',
          [str(Fraction(cap[n,u,v],1<<n)) for u,v in UV],flush=True)

@lru_cache(None)
def K(n,i,a):
    if a<0 or a>n: return 0
    return sum((-1)**j*comb(i,j)*comb(n-i,a-j)
               for j in range(max(0,a+i-n),min(a,i)+1))

def system(m):
    n=12-m
    idx=[(a,b) for a,b in product(range(m+1),range(n+1)) if a+b<=5]
    rows={}
    def add(row,rhs4096):
        x=tuple(row)
        rows[x]=min(rows.get(x,rhs4096),rhs4096)
    for i,j in product(range(m+1),range(n+1)):
        row=[K(m,i,a)*K(n,j,b) for a,b in idx]
        add(row,4096); add([-x for x in row],0)
    initial=len(rows)
    for s,t in product(range(m+1),range(n+1)):
        k=s+t
        if k<6: continue
        for i,j in product(range(m-s+1),range(n-t+1)):
            mean=np.array([K(m-s,i,a)*K(n-t,j,b) for a,b in idx])
            dx=np.array([-2*s*K(m-s,i,a-1)*K(n-t,j,b) for a,b in idx])
            dy=np.array([-2*t*K(m-s,i,a)*K(n-t,j,b-1) for a,b in idx])
            for u,v in UV:
                for e,x,y in product((1,-1),repeat=3):
                    add(2*e*u*mean+v*(x*dx+y*dy),
                        (cap[k,u,v]<<(12-k))+4096*e*u)
    return idx,np.array(list(rows),dtype=np.int64),np.array(list(rows.values())),initial

M=256
DEN=20*M**5
Q=1<<34
ETA=1024
def zbern(d,j,l,r):
    # DEN times jth degree-five Bernstein coefficient of z^d on [l/M,r/M].
    return sum((20//comb(5,k))*comb(j,k)*comb(d,k)*l**(d-k)*(r-l)**k*M**(5-d)
               for k in range(min(j,d)+1))

def intervals(m):
    idx,I,B,first=system(m)
    A=I.astype(float); b=B/4096
    keep=set(range(first)); n=12-m
    C=[comb(m,a)*comb(n,t) for a,t in idx]
    deg=[a+t for a,t in idx]
    diff=[a-t for a,t in idx]
    def solve(obj,eq=None,target=None,limit=None):
        while True:
            sel=np.array(sorted(keep))
            res=linprog(-obj,A_ub=A[sel],b_ub=b[sel],A_eq=eq,b_eq=target,
                        bounds=(None,None),method='highs')
            assert res.success,res.message
            if limit is not None and -res.fun<limit: return res,sel
            viol=np.einsum('ij,j->i',A,res.x)-b
            if viol.max()<1e-7: return res,sel
            ii=np.argpartition(viol,-min(12,len(viol)))[-12:]
            new={int(i) for i in ii if viol[i]>1e-7}
            if new<=keep: return res,sel
            keep.update(new)

    def verify(w,offset,den,res,sel):
        # y rounded to dyadic nonnegative dual multipliers. Each unknown
        # common Fourier coefficient satisfies |c_ab| <= 1, so the exact
        # l1 residual supplies a rigorous error term without rational LP.
        y=[(int(i),int(round(-v*Q))) for i,v in zip(sel,res.ineqlin.marginals)
           if v<0 and round(-v*Q)>0]
        row=[0]*len(idx); rhs=0
        for i,k in y:
            rhs+=k*int(B[i])
            for j,a in enumerate(I[i].tolist()): row[j]+=k*a
        num=4096*Q*offset+den*rhs+4096*sum(abs(Q*a-den*c) for a,c in zip(w,row))
        denom=4096*Q*den
        return num<=0 or num*num<=5*denom*denom

    def cell(l,r,sg):
        z=(l+r)/(2*M); p=(1-z)/2
        eq=np.array([c*z**d for c,d in zip(C,deg)])
        obj=np.array([-2*sg*k*c*z**(d-1) if d else 0
                      for c,d,k in zip(C,deg,diff)])
        mid,_=solve(obj,[eq],[p])
        if -mid.fun>sqrt(5)+1e-8: return False
        eta=int(round(-mid.eqlin.marginals[0]*ETA))
        for j in (0,5,2,3,1,4):
            Z=[zbern(d,j,l,r) for d in range(6)]
            w=[c*((-2*sg*k*ETA*Z[d-1] if d else 0)-eta*Z[d])
               for c,d,k in zip(C,deg,diff)]
            offset=eta*((DEN-Z[1])//2)
            assert (DEN-Z[1])%2==0
            den=ETA*DEN
            obj=np.array([x/den for x in w])
            res,sel=solve(obj,limit=sqrt(5)-offset/den-1e-7)
            if not verify(w,offset,den,res,sel): return False
        return True
    def cover(l,r,sg,bad):
        if cell(l,r,sg): return
        if r==l+1: bad.append(l); return
        t=(l+r)//2
        cover(l,t,sg,bad); cover(t,r,sg,bad)
    for sg in (1,-1):
        bad=[]
        cover(0,255,sg,bad)
        runs=[]
        for l in bad:
            if runs and runs[-1][1]==l: runs[-1][1]=l+1
            else: runs.append([l,l+1])
        print('m',m,'orientation',sg,'uncovered z*256 intervals',runs,
              'active constraint pool',len(keep),flush=True)

# Take z=1-2p >= 0 by simultaneous input and output complement.
# Cases m and 12-m are interchanged by negating the signed objective.
for m in (1,2,3,4,5,6,0): intervals(m)
```
