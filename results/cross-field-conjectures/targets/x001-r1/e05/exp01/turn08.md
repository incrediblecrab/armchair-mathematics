```python
from itertools import permutations, product
from fractions import Fraction as F
from math import isqrt
from time import monotonic
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

# Compress the matched-slice exclusion into a short, independently replayable
# certificate. Seek small integer sign masses at knots, not floating LP optima.
tail = list(product((-1, 1), repeat=2))
def canon(h):
    return h if next(x for x in h if x)>0 else tuple(-x for x in h)
def orb(h):
    return {canon((h[0], y*h[1], *(h[2+tail.index((i*y,j*z))] for i,j in tail))) for y,z in tail}

raw = set()
for typ in ("000011","001111","011112","111111","111113","111122","111223"):
    for v in set(permutations(map(int,typ))):
        ix = [i for i in range(6) if v[i]]
        for signs in product((-1,1), repeat=len(ix)-1):
            h = list(v)
            for i,z in zip(ix[1:], signs):
                h[i] *= z
            raw.add(tuple(h))
R = sorted({min(orb(h)) for h in raw})
S = sorted({min(orb((1,)+s)) for s in product((-1,1),repeat=5)})
A4 = np.array([[4*sum(abs(sum(x*y for x,y in zip(s,h))) for s in orb(t))//len(orb(t))
                for t in S] for h in R], dtype=np.int64)
assert (len(raw),len(R),len(S))==(3254,848,10)

poly = []
for i,j,*h in R:
    p = sum(h)
    q = sum(a*x for x,(a,b) in zip(h,tail))
    t = sum(b*x for x,(a,b) in zip(h,tail))
    poly.append((400*i*i+225*j*j+225*t*t, 640*i*p+270*j*q, 256*p*p+81*q*q-225*t*t))

def ceilroot(x):
    return 0 if not x else 1+isqrt((x.numerator-1)//x.denominator)

# Add a violated continuum inequality at its exact rational worst point.
# Local coordinate t is in [0,1] on interval k/K <= l <= (k+1)/K.
def examine(M, D, K):
    ms = A4 @ M.T
    failures = []
    zeros = []
    posgap = None
    scale = (4*D*K)**2
    for k in range(K):
        for h,(A,B,C) in enumerate(poly):
            x = int(ms[h,k])
            y = int(ms[h,k+1])-x
            c0 = 625*K*K*x*x-(4*D)**2*(K*K*A+K*k*B+k*k*C)
            c1 = 1250*K*K*x*y-(4*D)**2*(K*B+2*k*C)
            c2 = 625*K*K*y*y-(4*D)**2*C
            t,v = (F(0),F(c0)) if c1+c2>=0 else (F(1),F(c0+c1+c2))
            if c2>0 and -2*c2<c1<0:
                t,v = F(-c1,2*c2),F(c0)-F(c1*c1,4*c2)
            if v<0:
                failures.append((v,k,h,t))
            elif v==0:
                zeros.append((k,h))
            elif posgap is None or v<posgap:
                posgap=v
    return sorted(failures),len(zeros),None if posgap is None else posgap/(625*scale)

# Cut at a nearby low-denominator point if possible; keep the exact point
# otherwise. Integer rounding of the lower bound is valid for integer masses.
def template(k,h,t,D,K):
    n,m=t.numerator,t.denominator
    L=F(k+t,K)
    A,B,C=poly[h]
    rhs=ceilroot((4*m*D)**2*(A+L*(B+C*L))/625)
    return n,m,rhs

def solve(D,K,budget):
    start=monotonic()
    cuts={}
    n=10*(K+1)
    def add(k,h,t):
        i,j,b=template(k,h,t,D,K)
        cuts[(k,h,t)]=(i,j,b)
    for k in range(K):
        for h in range(len(R)):
            if np.count_nonzero(R[h])==2:
                for t in (F(0),F(1,2),F(1)):
                    add(k,h,t)
    for iteration in range(75):
        if monotonic()-start>=budget:
            return None,"budget"
        E=np.kron(np.eye(K+1),np.ones((1,10)))
        rows=[]; rhs=[]
        for (k,h,t),(i,j,b) in cuts.items():
            row=np.zeros(n)
            row[10*k:10*k+10]=((j-i)/j)*A4[h]
            row[10*k+10:10*k+20]=(i/j)*A4[h]
            rows.append(row);rhs.append(b/j)
        c=np.tile([0,5,0,7,3,8,2,0,0,0],K+1)
        res=milp(c,integrality=np.ones(n),bounds=Bounds(np.zeros(n),np.full(n,D)),
                 constraints=[LinearConstraint(E,D,D),LinearConstraint(csr_matrix(rows),rhs,np.inf)],
                 options={"time_limit":min(7,max(.1,budget-(monotonic()-start))),"mip_rel_gap":.1})
        if res.x is None:
            return None,("infeasible" if res.status==2 else res.message)
        M=np.rint(res.x).astype(np.int64).reshape(K+1,10)
        assert np.all(M>=0) and np.all(M.sum(axis=1)==D)
        failures,nzero,gap=examine(M,D,K)
        if not failures:
            return (M.tolist(),nzero,gap,iteration),"certified"
        old=len(cuts)
        for v,k,h,t in failures[:100]:
            for lim in (8,32,128,1000,None):
                u=t.limit_denominator(lim) if lim else t
                i,j,b=template(k,h,u,D,K)
                got=int(A4[h]@((j-i)*M[k]+i*M[k+1])) if j<10**8 else sum(
                    int(x)*((j-i)*int(y)+i*int(z)) for x,y,z in zip(A4[h],M[k],M[k+1]))
                if got<b and (k,h,u) not in cuts:
                    add(k,h,u)
                    break
        if len(cuts)==old:
            return None,"solver tolerance; certificate not accepted"
    return None,"iteration budget"

start=monotonic()
found=False
for K in (1,2,3,4,6,8):
    for D in (25,50,100,200,500):
        remaining=240-(monotonic()-start)
        if remaining<=0:
            break
        out,status=solve(D,K,min(14,remaining))
        if out is not None:
            M,nzero,gap,iteration=out
            print("CERTIFIED: K,D",K,D,"masses in lexicographic sign-orbit order",M,
                  "zero-minimum interval/ray orbits",nzero,"minimum among positive squared minima",gap,
                  "cut iterations",iteration,flush=True)
            found=True
            break
        print("K,D",K,D,status,flush=True)
    if found or monotonic()-start>=240:
        break
print("sign-orbit reps",S)
```
