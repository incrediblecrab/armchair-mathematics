```python
from itertools import permutations
from math import factorial
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Full split composition enumerator of the SAME 7-by-15 singleton matrix X.
# Mark a singleton in the larger outside layer and translate it to 0.
# W = {0} union X, sum X = 1 (the all-ones vector).
# For a subset sum v write t_i = number of its coordinates equal to i.
# The union of the 105 matching kernels is exactly the vectors with equally
# many 1s and 2s: pair their positions and match the remaining zeros.
# Splitting the unmatched double 1:1 therefore forbids W 8-subsets with
# t0=t1. Splitting it 2:0 forbids W 7-subsets with t1=t0+1 (leave a
# position v_u=1 unmatched). These are equivalent to checking all matchings.

def comps(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)]
def multi(t):
    n=factorial(sum(t))
    for k in t: n//=factorial(k)
    return n

# K[d,e] is the sum of omega^(h.v) over vectors v of composition e when
# h has composition d. Store a+b*omega as an integer pair.
def K(n):
    out={}
    for d in comps(n):
        P={(0,0):(1,0)}
        for s in range(3):
            for _ in range(d[s]):
                T=P.copy()
                for (i,j),(a,b) in P.items():
                    rot=((a,b),(-b,a-b),(b-a,-a))
                    for key,(c,f) in [((i+1,j),rot[s]),((i,j+1),rot[-s%3])]:
                        g,l=T.get(key,(0,0))
                        T[key]=g+c,l+f
                P=T
        out[d]={e:P[e[1:]] for e in comps(n)}
    return out
K7,K15=K(7),K(15)
def canonical(e,t):
    # Replacing every coefficient z by alpha*z+beta replaces its image
    # y by alpha*y+beta*1. The six symbol permutations are all affine.
    return max((tuple(e[i] for i in p),tuple(t[i] for i in p))
               for p in permutations(range(3)))
Z=set()
def forbid(e,t): Z.add(canonical(e,t))
for t in [(7,0,0),(6,1,0),(6,0,1),(5,0,2)]:
    forbid((14,1,0),t)
for t in [(7,0,0),(6,0,1)]: forbid((13,2,0),t)
forbid((13,1,1),(7,0,0))
forbid((12,3,0),(7,0,0))
for t in comps(7):
    if t[0]==t[1]:
        for j in [7,8]: forbid((15-j,j,0),t)
    if t[1]==t[0]+1:
        for j in [6,7]: forbid((15-j,j,0),t)
rows=sorted({canonical(e,t) for e in comps(15) for t in comps(7)})
idx={r:i for i,r in enumerate(rows)}
zi=[idx[r] for r in sorted(Z)]

def column(d,w):
    out=[]
    for e,t in rows:
        a,b=K15[w][e]
        c,f=K7[d][t]
        out.append(2*a*c-a*f-b*c+2*b*f) # trace(K15 * conjugate(K7))
    return np.array(out,dtype=np.int64)
D0=(7,0,0)
DL=(0,7,0)
zero=column(D0,(15,0,0))//2
ds=[d for d in comps(7) if d[1]>=d[2] and d not in (D0,DL)]
cols=[]
starts=[]
mass=[]
for d in ds:
    starts.append(len(cols))
    mass.append(multi(d)//(2 if d[1]==d[2] else 1))
    for w in comps(15):
        if (w[1]-w[2]-d[1]+d[2])%3: continue
        if d[1]==d[2] and w[1]<w[2]: continue
        cols.append(column(d,w))
end=starts[1:]+[len(cols)]
mass=np.array(mass,dtype=np.int64)
assert sum(mass)==1092
A=np.stack(cols,axis=1)
# Every inverse Fourier count is nonnegative; forbidden ones also <= 0.
F=np.concatenate((-A,A[zi]),axis=0)
E=np.zeros((len(ds),len(cols)))
for i,(s,b) in enumerate(zip(starts,end)): E[i,s:b]=1
# Subtract group constants without changing the linear forms.
base=F[:,starts].copy()
for i,(s,b) in enumerate(zip(starts,end)):
    F[:,s:b]-=base[:,i,None]
base=base@mass
upper=sum(int(m)*F[:,s:b].max(axis=1) for s,b,m in zip(starts,end,mass))
excluded={(1,15,0),(10,6,0),(12,2,2),(11,4,1)}
profiles=[(c,a,b) for c in range(16) for a in range(17-c)
          for b in [16-c-a] if a>=b and (a-b)%3==0 and (c,a,b) not in excluded]
print("histogram groups, columns, enumerator rows, forbidden rows:",
      len(ds),len(cols),len(rows),len(zi),flush=True)
start=monotonic()
for c,a,b in profiles:
    # h=(1,...,1): X has a-1 in layer 0, c in layer 1, b in layer 2.
    f0=zero+column(DL,(a-1,c,b))
    fix=base+np.r_[-f0,f0[zi]]
    active=np.flatnonzero(fix+upper>0)
    G=F[active]
    g=fix[active]
    scales=np.maximum(1,np.maximum(np.abs(g),np.abs(G).max(axis=1)))
    obj=np.r_[np.zeros(len(cols)),1.]
    res=linprog(obj,A_ub=np.column_stack((G/scales[:,None],-np.ones(len(g)))),
                b_ub=-g/scales,A_eq=np.column_stack((E,np.zeros(len(ds)))),
                b_eq=mass,bounds=(0,None),method="highs-ds",
                options={"time_limit":min(8,max(1,270-(monotonic()-start)))})
    if res.success and res.fun>1e-8:
        # Exact separation certificate: nonnegative integer linear combination
        # of necessary <=0 forms, minimized over each histogram simplex.
        weights=[max(0,round(-float(v)*10**21/int(s)))
                 for v,s in zip(res.ineqlin.marginals,scales)]
        nz=np.flatnonzero(weights)
        q=np.array([weights[i] for i in nz],dtype=object)
        u=q@G[nz].astype(object)
        lb=int(q@g[nz].astype(object))+sum(int(m)*min(u[s:b])
                                            for s,b,m in zip(starts,end,mass))
        print((c,a,b),"EXCLUDED" if lb>0 else "uncertified",
              "exact margin",lb,"nonzero multipliers",len(nz),flush=True)
    else:
        print((c,a,b),"LP feasible" if res.success else res.message,
              "active inequalities",len(g),flush=True)
    if monotonic()-start>267: break
```
