```python
import math
from fractions import Fraction as F
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

def C(n,k):
    return math.comb(n,k) if 0<=k<=n else 0

def screen(n,d):
    # For ANY Boolean signed-product correction let U be its integer
    # radial quotient in the negative-bit basis, as in turn 3.
    B=[[C(n-d,k-i) for i in range(d+1)] for k in range(n+1)]
    W=[C(n,k) for k in range(n+1)]
    mass=1<<n
    step=1<<(n-d+1)
    g=[sum((n+1-2*k)*B[k][i] for k in range(n+1))//step for i in range(d+1)]
    hit=((mass+math.isqrt(d*mass**2))//2)//step+1
    biases=[(1,2),(1,3),(2,3),(1,4),(3,4),(2,5),(3,5),(1,5),(4,5)]
    # At bias h/q, expand the integer multilinear indicator y=(f+1)/2
    # in centered negative bits. For each j-set S its coefficient times
    # q^(d-j) is an integer. Sum of these integers is D[j] dot U,
    # by substituting p=(h+T)/q on the diagonal and extracting [T^j].
    Ds={}
    for h,q in biases:
        Ds[h,q]=[[sum(C(i,r)*C(d-i,j-r)*(-1)**(j-r)*
                         h**(i-r)*(q-h)**(d-i-j+r)
                         for r in range(max(0,j-d+i),min(i,j)+1))
                    for i in range(d+1)] for j in range(d+1)]
    # Each cut below follows from E[y^2]=E[y]. The jth centered level
    # costs >= (2k+1)D_j - C(n,j)k(k+1), simultaneously for ANY
    # integer k. Use candidate-specific tangents but impose them globally.
    rows=B.copy(); lo=[0]*len(B); hi=W.copy()
    keys=set()
    def cut(u,h,q):
        D=Ds[h,q]; a=[sum(v*x for v,x in zip(row,u)) for row in D]
        t=a[0]; scale=q**d
        ks=[a[j]//C(n,j) for j in range(1,d+1)]
        ww=[(h*(q-h))**j for j in range(1,d+1)]
        row=[(2*t-scale)*D[0][i]+sum(w*(2*k+1)*D[j][i]
                    for j,(k,w) in enumerate(zip(ks,ww),1)) for i in range(d+1)]
        rhs=t*t+sum(w*C(n,j)*k*(k+1) for j,(k,w) in enumerate(zip(ks,ww),1))
        err=sum(v*x for v,x in zip(row,u))-rhs
        if err<=0: return None
        gcd=math.gcd(*row)
        assert gcd>0
        # Integral U permits rounding the RHS down exactly.
        return tuple(v//gcd for v in row),rhs//gcd,F(err,scale*scale)
    print("n,d",n,d,"hit gain",F(2*hit*step,mass)-1,flush=True)
    for it in range(100):
        M=np.array(rows,dtype=float); L=np.array(lo,dtype=float); H=np.array(hi,dtype=float)
        sc=np.maximum(1,np.max(abs(M),axis=1))
        R=milp(-np.array(g,dtype=float),integrality=np.ones(d+1),
               bounds=Bounds(-np.inf,np.inf),
               constraints=LinearConstraint(M/sc[:,None],L/sc,H/sc),
               options={"mip_rel_gap":0,"time_limit":6})
        if R.x is None:
            print("  no candidate",R.message,flush=True); break
        u=tuple(int(round(x)) for x in R.x)
        assert all(0<=sum(b*x for b,x in zip(r,u))<=w for r,w in zip(B,W))
        gain=sum(a*b for a,b in zip(u,g))
        new=[]
        for h,q in biases:
            c=cut(u,h,q)
            if c is not None and c[:2] not in keys:
                keys.add(c[:2]); new.append((h,q,c))
        if it<4 or it%10==0 or not new or gain<hit:
            print("  round",it,"gain",F(2*gain*step,mass)-1,
                  "dual units",(-R.mip_dual_bound if R.mip_dual_bound is not None else None),
                  "failed biases",[(h,q,round(float(c[2]),6)) for h,q,c in new],
                  "cuts",len(keys),flush=True)
        if gain<hit and R.success: break
        if not new:
            if gain>=hit:
                print("  quotient",u,"passes all exact bias-energy tests",
                      all(cut(u,h,q) is None for h,q in biases),flush=True)
            break
        for _,_,(r,b,_) in new:
            rows.append(r); hi.append(b); lo.append(-np.inf)

for n,d in [(15,7),(17,9),(21,11)]:
    screen(n,d)
```
