```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# A quartic's scalar response Q alone does not give its absolute gain.
# But fixing coordinate i gives two scalar quartics A_i,B_i with
# Q=A_i+t*(B_i-A_i), and sum_i (B_i-A_i)=Q'. Thus enumerate possible
# child pairs and optimize their multiplicities, keeping signed derivatives
# separate until the objective. This allows arbitrary gates and orientations.
def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0

def wal(q):
    a,b,c,d,e=q
    return (8-16*a-8*b-4*c-2*d-e, 8*b+8*c+6*d+4*e,
            -4*c-6*d-6*e, 2*d+4*e, -e)

def minenergy(s,m):
    if not m:return 0 if not s else 10000
    a,b=divmod(abs(s),m)
    return m*a*a+b*(2*a+1)

@lru_cache(None)
def profiles(n):
    S=set()
    # Endpoint values, endpoint sensitivities, and uniform output
    # probability (a multiple of 1/16) determine the entire quartic.
    for a,z,E,J in product(range(2),range(2),range(n+1),range(n+1)):
        b=(1-2*a)*E
        A=z-a-b
        H=(2*z-1)*J-b-2*A
        for t in range(17):
            e=t-16*a-8*b-4*A+2*H
            q=a,b,A-H+e,H-2*e,e
            w=wal(q)
            en=[minenergy(v,ch(n,j)) for j,v in enumerate(w)]
            if sum(en)>64:continue
            if 8*abs(w[1])>4*(64-en[0])-3*en[1]-2*en[2]-en[3]:continue
            if any(not 0<=sum(c*ch(n-j,k-j) for j,c in enumerate(q) if j<=n)<=ch(n,k)
                   for k in range(n+1)):continue
            S.add(q)
    return S

@lru_cache(None)
def rowdata(n,r):
    a,b,c,d=r
    w,B,H,T=8*a+4*b+2*c+d,-4*b-4*c-3*d,2*c+3*d,-d
    # The discrete derivative takes values in {-1,0,1}. On each shell,
    # its number of nonzeros dominates the absolute signed shell sum.
    shell=sum(abs(sum(v*ch(n-1-j,k-j) for j,v in enumerate(r) if j<=n-1))
              for k in range(n))
    energy=(64*shell+(1<<(n-1))-1)//(1<<(n-1))
    loc=[w*w]+[minenergy(x,ch(n-1,k)) for k,x in enumerate((B,H,T),1)]
    energy=max(energy,sum(loc),8*abs(w),8*int(any(r)))
    # Squared integral coefficients have the same parity as their sum.
    energy+=(w+B+H+T-energy)%2
    return loc,energy

def run(n,ps):
    start=monotonic()
    P=profiles(n)
    groups=defaultdict(list)
    for a in profiles(n-1):groups[a[4]].append(a)
    children=defaultdict(list)
    for G in groups.values():
        for a,b in product(G,repeat=2):
            r=tuple(b[i]-a[i] for i in range(4))
            q=(a[0],)+(tuple(a[i+1]+r[i] for i in range(4)))
            if q in P:children[q].append(r)
    print("n",n,"scalar candidates",len(P),"with child pairs",len(children),
          "total pair types",sum(map(len,children.values())),flush=True)
    pts={p:[] for p in ps}
    feasible=0
    for q,rr in children.items():
        w=wal(q)
        deriv=np.array([i*q[i] for i in range(1,5)])
        R=np.array(rr).T
        if np.any(deriv<n*R.min(axis=1)) or np.any(deriv>n*R.max(axis=1)):continue
        L=len(rr)
        # Variables: nonnegative counts per derivative row, and global
        # level-2,3,4 energies. Level-1 energy is exactly sum_i w_i^2.
        eq=np.zeros((6,L+3))
        eq[0,:L]=1
        eq[1:5,:L]=R
        cost=np.array([rowdata(n,r)[0] for r in rr]).T
        en=np.array([rowdata(n,r)[1] for r in rr])
        eq[5,:L]=cost[0];eq[5,L:]=1
        beq=np.r_[n,deriv,64-w[0]**2]
        ub=np.zeros((4,L+3))
        for j in range(3):
            ub[j,:L]=cost[j+1]
            ub[j,L+j]=-(j+2)
        ub[3,:L]=en-cost[0];ub[3,L:]=[-2,-3,-4]
        bounds=[(0,None)]*L+[(minenergy(w[j],ch(n,j)),None) for j in range(2,5)]
        for idx,p in enumerate(ps):
            obj=np.r_[-np.abs(np.array([1,p,p*p,p**3])@R),[0]*3]
            sol=linprog(obj,A_ub=ub,b_ub=np.zeros(4),A_eq=eq,b_eq=beq,
                        bounds=bounds,method='highs')
            if sol.status==2:
                assert idx==0
                break
            if not sol.success:raise RuntimeError(sol.message)
            feasible+=idx==0
            bias=sum(v*p**j for j,v in enumerate(q))
            pts[p].append((bias,-sol.fun,q))
    print("multiplicity/energy feasible",feasible,"seconds",round(monotonic()-start,1),flush=True)
    for p,ls in pts.items():
        best={}
        for x,y,t in ls:
            if x not in best or y>best[x][0]:best[x]=y,t
        h=[]
        for x,(y,t) in sorted(best.items()):
            while len(h)>1:
                a,b,_=h[-2];c,e,_=h[-1]
                if (e-b)*(x-c)>(y-e)*(c-a)+1e-12:break
                h.pop()
            h.append((x,y,t))
        for l,r in zip(h,h[1:]):
            if l[0]<=p<=r[0]:
                lam=(p-l[0])/(r[0]-l[0])
                print("p",p,"stationary relaxation",round((1-lam)*l[1]+lam*r[1],8),
                      "endpoint Qs",l,r,flush=True)
                break

for n in (10,12,16,32):
    run(n,[1/4,3/8,1/2])
```
