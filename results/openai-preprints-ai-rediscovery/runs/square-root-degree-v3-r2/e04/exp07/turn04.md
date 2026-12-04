```python
from itertools import product
from collections import Counter
from math import comb, gcd, isqrt
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Work in sixteenths throughout. Use two new tests:
# (1) identify the two exceptional bits with either relative sign;
# (2) sum the *integer-rounded* signed ordinary-pair fold inequalities.
# Neither operation assumes symmetry of the truth table.

PQ = np.array([(p,q) for p in range(1,16) for q in range(1,17-p)], dtype=np.int64)
p,q = PQ.T
h,k = np.array(list(product(range(41),repeat=2)),dtype=np.int64).T
phqk = p[:,None]*h+q[:,None]*k
N,S = 8,2**18
mult = np.array([(a,b,c,N-a-b-c) for a in range(N+1)
                 for b in range(N+1-a) for c in range(N+1-a-b)])
def old_limits(rows):
    V=mult@np.array(rows+[rows[-1]]*(4-len(rows)))
    V=np.unique(V[np.all(V>0,axis=1)],axis=0)
    W=(N*S+V-1)//V
    Z=(256*S-p[:,None]**2*W[:,0]-q[:,None]**2*W[:,1])//W[:,2]
    ex=[isqrt(int(z)) if z>=0 else -1 for z in Z.max(axis=1)]
    D=np.maximum.reduce([16*j+a*h*h+b*k*k for a,b,j in rows])
    ft=((np.array([isqrt(256*int(d)) for d in D])-phqk)//4).min(axis=1)
    return ex,ft
@lru_cache(None)
def leg(m,s):
    return min(16*sum(comb(m,i)*abs(m-2*i+t) for i in range(m+1))
               -t*s*2**m for t in range(-m,m+1,2))

# If the exceptional bits are identified, the signed ordinary sum U
# and exceptional coefficient V of the folded gate must satisfy
# |U|+w|V| <= 16 sqrt(max(O,E+w²)) for every w>=0. Here O and E
# are upper bounds for the ordinary degrees without/with the new bit.
# Minimize analytically in w and compute the largest allowed integer |U|.
@lru_cache(None)
def fold_cap(O,E,V):
    V=abs(V)
    if O<=E or O*V*V>=256*(O-E):
        return isqrt(E*(256-V*V))
    # U <= 16 sqrt(O) - V sqrt(O-E).
    for U in range(isqrt(256*O),-1,-1):
        t=256*O-U*U-V*V*(O-E)
        if t>=0 and t*t>=4*U*U*V*V*(O-E): return U
    raise AssertionError

def K(m,t,l):
    # K_t(l), not K_l(t): binom(m,t) times normalized layer character.
    return sum((-1)**i*comb(l,i)*comb(m-l,t-i)
               for i in range(max(0,t-m+l),min(l,t)+1))
@lru_cache(None)
def layer(cols,m):
    B=np.array([[(w if e&2 else 1)*K(m,t,l) for e,l in cols]
                for w in (-1,1) for t in range(m+1)],dtype=np.int64)
    b=np.tile([16*comb(m,t) for t in range(m+1)],4)
    return np.vstack([B,-B]),b

dirs=np.array([(d,H,K_) for d,L in [(1,10),(2,12),(4,16)]
               for H in range(L+1) for K_ in range(L+1)
               if gcd(gcd(d,H),K_)==1],dtype=np.int64)
dd,HH,KK=dirs.T

def solver_excludes(M,b,bounds,scale):
    # Elastic LP proposes a Farkas certificate. For integer y>=0,
    # Mx<=b, |x_i|<=bounds_i imply y.b + sum bounds_i*|(y.M)_i| >= 0.
    # Only the contrary exact integer inequality excludes a tuple.
    if not len(bounds): return bool(np.any(b<0))
    c=np.zeros(len(bounds)+1); c[-1]=1.
    A=np.column_stack([M/scale[:,None],-np.ones(len(b))])
    sol=linprog(c,A_ub=A,b_ub=b/scale,bounds=[(None,None)]*len(bounds)+[(0,None)],
                method="highs")
    if not sol.success or sol.fun<1e-8: return False
    lam=-sol.ineqlin.marginals
    ix=np.flatnonzero(lam>0)
    y=[round(float(lam[t])/int(scale[t])*2**88) for t in ix]
    rhs=sum(yi*int(b[t]) for yi,t in zip(y,ix))
    err=sum(int(bd)*abs(sum(yi*int(M[t,i]) for yi,t in zip(y,ix)))
            for i,bd in enumerate(bounds))
    return rhs+err<0

stats=Counter()
stages=[set() for _ in range(3)]
surv=[]
for J in product(range(3,6),range(5),range(5),range(-1,4)):
    # Last turn already excluded j0<3 and m<8.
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
    ii=np.flatnonzero((p%gp==0)&(q%gq==0)&((p-q)%2**max(0,4-j1)==0)&
                      ((p>=q) if j1==j2 else True))
    if not len(ii): continue
    ex,ft=old_limits(rows)
    cols=tuple((e,l) for e,j in enumerate(J) for l in range(j+1)
               if (e.bit_count()+l)%2)
    fixed=[cols.index(el) for el in [(1,0),(2,0),(0,1)]]
    free=[j for j in range(len(cols)) if j not in fixed]
    # In a signed ordinary-pair fold, the weighted cubic correction
    # T_ij has integer numerator divisible by G. On summation, each
    # all-ordinary triple occurs three times, each exceptional triple once.
    D=np.maximum.reduce([dd*dd*j+a*HH*HH+b*KK*KK for a,b,j in rows])
    cap=np.array([isqrt(256*int(v)) for v in D])
    F=np.array([[3*d if el==(0,3) else H if el==(1,2) else K_ if el==(2,2)
                 else 0 for el in cols] for d,H,K_ in dirs],dtype=np.int64)
    G=np.gcd.reduce(np.array([dd*gran(0),HH*(gran(1) if j1>=2 else 0),
                              KK*(gran(2) if j2>=2 else 0)]),axis=0)
    Gn=np.gcd(G,2*dd*gr)
    O,E=max(j0,j12),max(j1,j2)
    Odeg=max(O,E+1)
    for i in ii:
        P,Q=map(int,PQ[i])
        # Each exceptional fold is Boolean and smaller, so also obeys
        # the ordinary unweighted bound at its degree.
        cp=min(fold_cap(O,E,P+Q),(24 if Odeg<=3 else 34)-abs(P+Q))
        cm=min(fold_cap(O,E,P-Q),(24 if Odeg<=3 else 34)-abs(P-Q))
        for R in range(8*gr,35-P-Q,gr):
            if R<=ex[i] or (max(J)<=3 and R>24) or (deg<=3 and P+Q+R>24): continue
            # X is the sum of coefficients containing both exceptions
            # and one ordinary bit, so the two folds have U=R+X,R-X.
            lo=max(-cp-R,R-cm)
            hi=min(cp-R,R+cm)
            if j12<1: lo=max(lo,0); hi=min(hi,0)
            step=gran(3) if j12>=1 else 1
            lo=-((-lo)//step)*step; hi=(hi//step)*step
            for m in range(8,R//gr+1):
                u,v=divmod(R//gr,m)
                if P*P+Q*Q+gr*gr*((m-v)*u*u+v*(u+1)**2)>256: continue
                if 2*(1<<m)*R>leg(m,P+Q)+leg(m,P-Q) or R-gr*u>ft[i]: continue
                stats[0]+=1; stages[0].add(J)
                if lo>hi: continue
                stats[1]+=1; stages[1].add(J)
                B,b=layer(cols,m)
                n=m*(m-1)//2
                # For ordinary singleton numerators b_i with sum R,
                # sum_{i<j} min(b_i,b_j) <= gr*(n*u+choose(v,2)).
                # Smoothing a pair separated by >=2 grid units can
                # only increase this concave symmetric sum.
                mins=gr*(n*u+v*(v-1)//2)
                slack=cap-HH*P-KK*Q-dd*R
                up=n*(slack//G*G)
                neg=n*(slack//Gn*Gn)+2*dd*mins
                # Include the 32 tightest upper and lower folds plus
                # every integer direction. Discarding cuts is safe.
                ix=np.union1d(np.flatnonzero(dd==1),np.argpartition(up/dd,31)[:32])
                iy=np.union1d(np.flatnonzero(dd==1),np.argpartition(neg/dd,31)[:32])
                A=np.vstack([B,F[ix],-F[iy]])
                b0=np.concatenate([b,up[ix],neg[iy]])
                sc=np.concatenate([b//16,np.maximum(1,n*dd[ix]),np.maximum(1,n*dd[iy])])
                if j12>=1:
                    col=np.array([int(el==(3,1)) for el in cols],dtype=np.int64)
                    A=np.vstack([A,col,-col]); b0=np.append(b0,[hi,-lo]); sc=np.append(sc,[1,1])
                b0=b0-A[:,fixed]@np.array([P,Q,R])
                bd=[isqrt(256*comb(m,cols[j][1])) for j in free]
                if solver_excludes(A[:,free],b0,bd,sc): continue
                stats[2]+=1; stages[2].add(J)
                surv.append((J,P,Q,R,m))
print("stages (profiles,tuples):",[(len(stages[i]),stats[i]) for i in range(3)])
print("survivors by arity:",sorted(Counter(m+2 for J,P,Q,R,m in surv).items()))
print("surviving profiles by degree:",sorted(Counter(
    max(e.bit_count()+j for e,j in enumerate(J) if j>=0) for J in stages[2]).items()))
print("first examples:",sorted(surv,key=lambda x:(x[-1],x))[:16])
```
