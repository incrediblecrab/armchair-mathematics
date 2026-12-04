```python
from itertools import product
from collections import defaultdict, Counter
from math import comb, isqrt
import numpy as np
from scipy.optimize import linprog

# Generate the previous turn's minimal-arity candidates.
PQ = np.array([(p,q) for p in range(1,16) for q in range(1,17-p)], dtype=np.int64)
p,q = PQ.T
h,k = np.array(list(product(range(41), repeat=2)), dtype=np.int64).T
phqk = p[:,None]*h + q[:,None]*k
N,S = 8,2**18
mult = np.array([(a,b,c,N-a-b-c) for a in range(N+1)
                 for b in range(N+1-a) for c in range(N+1-a-b)])
def limits(rows):
    V = mult @ np.array(rows+[rows[-1]]*(4-len(rows)))
    V = np.unique(V[np.all(V>0,axis=1)],axis=0)
    W = (N*S+V-1)//V
    Z = (256*S-p[:,None]**2*W[:,0]-q[:,None]**2*W[:,1])//W[:,2]
    ex = [isqrt(int(z)) if z>=0 else -1 for z in Z.max(axis=1)]
    D = np.maximum.reduce([16*j+a*h*h+b*k*k for a,b,j in rows])
    ft = ((np.array([isqrt(256*int(d)) for d in D])-phqk)//4).min(axis=1)
    return ex,ft
def leg(m,s):
    return min(16*sum(comb(m,i)*abs(m-2*i+t) for i in range(m+1))
               -t*s*2**m for t in range(-m,m+1,2))
legs = {(m,s):leg(m,s) for m in range(6,33) for s in range(-16,17)}
groups = defaultdict(list)
for J in product(range(1,6),range(5),range(5),range(-1,4)):
    j0,j1,j2,j12=J
    if j1<j2: continue
    rows=[(e&1,(e>>1)&1,j) for e,j in enumerate(J) if j>=0]
    deg=max(a+b+j for a,b,j in rows)
    d1=max(a+b+j for a,b,j in rows if a)
    d2=max(a+b+j for a,b,j in rows if b)
    do=max(a+b+j for a,b,j in rows if j)
    def gran(e): return 2**max(0,4-J[e]-int(J[e]==min(J)))
    gp=max(2**(5-d1),gran(1)); gq=max(2**(5-d2),gran(2))
    gr=max(2**(5-do),gran(0))
    ix=np.flatnonzero((p%gp==0)&(q%gq==0)&((p-q)%2**max(0,4-j1)==0)&
                      ((p>=q) if j1==j2 else True))
    if not len(ix): continue
    ex,ft=limits(rows)
    # Symmetrize over the m ordinary bits and take the globally odd part.
    # This preserves p,q,r and [-1,1], irrespective of whether f was odd.
    cols=tuple((e,l) for e,j in enumerate(J) for l in range(j+1)
               if (e.bit_count()+l)%2)
    for i in ix:
        P,Q=map(int,PQ[i])
        for R in range(6*gr,35-P-Q,gr):
            if R<=ex[i] or (j0<=2 and R>16): continue
            if (max(J)<=3 and R>24) or (deg<=3 and P+Q+R>24): continue
            for m in range(6,R//gr+1):
                u,v=divmod(R//gr,m)
                if P*P+Q*Q+gr*gr*((m-v)*u*u+v*(u+1)**2)>256: continue
                if 2*(1<<m)*R > legs[m,P+Q]+legs[m,P-Q]: continue
                if R-gr*u>ft[i]: continue
                groups[cols,m].append((J,P,Q,R))
print("input =",sum(map(len,groups.values())),"tuples;",len(groups),"odd layer systems")

# In each system beta[e,l] = sum of the Fourier coefficients in that
# row and ordinary level. The conditional layer means are B*(beta/C),
# C[e,l]=choose(m,l), B[e,l]=chi_e * K_l(layer). Global oddness
# allows us to fix the first exceptional input at +1. Both signs of
# every inequality are included in B, so B*(beta/C) <= 1.
def K(m,l,t):
    return sum((-1)**i * comb(t,i) * comb(m-t,l-i)
               for i in range(max(0,l-m+t),min(l,t)+1))
def layer_system(cols,m):
    C=np.array([comb(m,l) for e,l in cols], dtype=np.int64)
    B=np.array([[(w if e&2 else 1)*K(m,l,t) for e,l in cols]
                for w in (-1,1) for t in range(m+1)],dtype=np.int64)
    return C,np.concatenate([B,-B])
L=2**24
wins=[]; calls=0; reused=0
for (cols,m),records in groups.items():
    C,B=layer_system(cols,m)
    ip,iq,ir=map(cols.index,[(1,0),(2,0),(0,1)])
    free=[j for j in range(len(cols)) if j not in (ip,iq)]
    G=B[:,free]/C[free]
    c=np.array([-int(j==ir) for j in free],dtype=float)
    tgt=np.array([L*int(j==ir)*int(C[j]) for j in free],dtype=np.int64)
    bypair=defaultdict(list)
    for J,P,Q,R in records: bypair[P,Q].append((J,R))
    planes=[]
    for (P,Q),items in sorted(bypair.items()):
        rmin=min(R for J,R in items)
        ub=min((a-P*b-Q*d for a,b,d in planes),default=1000*L)
        if ub < L*rmin:
            reused+=1
            continue
        sol=linprog(c,A_ub=G,b_ub=1-(P*B[:,ip]+Q*B[:,iq])/16,
                    bounds=(None,None),method="highs")
        assert sol.success, sol.message
        calls+=1
        # The LP merely proposes a nonnegative integer multiplier y.
        # y.B times beta/C <= sum(y). For free columns bound residuals
        # by |beta_j|<=C_j. This yields the exact plane
        # L*R <= a-P*b-Q*d; no floating result is used to exclude.
        y=np.maximum(0,np.rint(-sol.ineqlin.marginals*L)).astype(np.int64)
        assert int(y.sum())*int(np.max(np.abs(B))) < 2**55
        moments=y@B
        a=16*(int(y.sum())+sum(abs(int(x)-int(v)) for x,v in zip(tgt,moments[free])))
        b,d=int(moments[ip]),int(moments[iq])
        planes.append((a,b,d))
        ub=min(ub,a-P*b-Q*d)
        wins.extend((J,P,Q,R,m) for J,R in items if L*R<=ub)
profiles={row[0] for row in wins}
deg=lambda J:max(e.bit_count()+j for e,j in enumerate(J) if j>=0)
print("LP proposals:",calls,"pair groups skipped by reused exact planes:",reused)
print("surviving profiles and tuples:",len(profiles),len(wins))
print("profiles by degree:",sorted(Counter(map(deg,profiles)).items()))
print("tuples by ordinary row maximum:",sorted(Counter(J[0] for J,P,Q,R,m in wins).items()))
print("tuples by arity:",sorted(Counter(m+2 for J,P,Q,R,m in wins).items()))
print("first surviving profiles, with a representative:",
      sorted({J:(P,Q,R,m) for J,P,Q,R,m in wins}.items())[:18])
```
