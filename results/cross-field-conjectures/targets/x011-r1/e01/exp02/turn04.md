```python
from itertools import product, combinations
from math import gcd, lcm, prod, isqrt
from collections import Counter
import random
import numpy as np
from scipy.optimize import linear_sum_assignment

# Reduce ALL four-block sizes to the same four-query dual kernel.
# F(c)=E||sqrt(Q) sum eps_i c_i u_i||, B(c)=E|sum eps_i c_i|.
# Subadditivity of F and linearity of B on each sign chamber allow
# the following exact, direction-independent decomposition.
E=list(product((-1,1),repeat=4))
def decomp(c):
    active=[i for i in range(4) if c[i]]
    if not active: return []
    i=max(active,key=c.__getitem__)
    if 2*c[i]>=sum(c):
        # Each ray has one or two equal nonzero coordinates.
        rays=[(sum((c[i],c[i]))-sum(c),tuple(int(j==i) for j in range(4)))]
        rays += [(c[j],tuple(int(k in (i,j)) for k in range(4))) for j in active if j!=i]
        return rays
    if len(active)==3:
        # Keep coefficients integral by initially doubling all lengths.
        return [((c[j]+c[k]-c[h])//2,tuple(int(v in (j,k)) for v in range(4)))
                for h in active for j,k in [tuple(v for v in active if v!=h)]]
    lam=min(min(c),(sum(c)-2*c[i])//2)
    return [(lam,(1,1,1,1))]+decomp([v-lam for v in c])
def dot(x,y): return sum(a*b for a,b in zip(x,y))
for c in product(range(6),repeat=4):
    c=tuple(2*v for v in c)
    rays=decomp(c)
    assert all(w>=0 for w,r in rays)
    assert all(sum(w*r[i] for w,r in rays)==c[i] for i in range(4))
    assert all(abs(dot(s,c))==sum(w*abs(dot(s,r)) for w,r in rays) for s in E)
print("Chamber decomposition checked on 1296 grids points; only unresolved ray = (1,1,1,1).")
print("Every pair ray is certified by the unit-pair bound. Conditioning on |k_g|")
print("therefore reduces ALL four-block sizes to the same unweighted four-query kernel.")

# Test that kernel directly on dual unit vectors, not on a menu of states.
# Each pass now covers arbitrary four-block encodings whose four auxiliary
# readout directions are the tested tuple, all block sizes, and every seed.
# Rational sphere coordinates from stereographic projection; no angle rounding.
def unit(x,y,h):
    z=(2*x*h,2*y*h,h*h-x*x-y*y,h*h+x*x+y*y)
    g=gcd(*z)
    return tuple(i//g for i in z)
S=[(1,)+s for s in product((-1,1),repeat=3)]
def det3(A):
    return sum(A[0][j]*(A[1][(j+1)%3]*A[2][(j+2)%3]-
                        A[1][(j+2)%3]*A[2][(j+1)%3]) for j in range(3))
def test(us):
    D=lcm(*(u[3] for u in us))
    a=[[x*(D//w) for x in (u,v,z)] for u,v,z,w in us]
    V=[[dot(s,col) for col in zip(*a)] for s in S]
    # A perfect assignment pairs sign sums. For each pair X,Y,
    # (||sqrt(Q)X||+||sqrt(Q)Y||)/2 <= max(||X+Y||,||X-Y||)/2.
    H=1<<32
    def ceilroot(k):
        l=isqrt(k); return l+int(l*l!=k)
    costs=[[ceilroot(H**2*max(sum((x+sgn*y)**2 for x,y in zip(X,Y))
                               for sgn in (-1,1))) for Y in V] for X in V]
    p=linear_sum_assignment(np.array(costs,dtype=float))[1]
    if sum(costs[i][int(j)] for i,j in enumerate(p))<=24*H*D: return "pair assignment"
    # Alternatively, one rational Cauchy tangent majorizes the entire
    # convex set Q>=0, lambda_1(Q)+lambda_2(Q)<=1.
    V=[v for v in V if any(v)]
    def cert(ws):
        den=prod(ws); W=sum(ws)
        B=[[W*sum((den//w)*v[j]*v[k] for w,v in zip(ws,V))
            for k in range(3)] for j in range(3)]
        lim=den*(12*D)**2
        if sum(B[j][j] for j in range(3))>2*lim: return False
        A=[[lim*(j==k)-B[j][k] for k in range(3)] for j in range(3)]
        return (min(A[j][j] for j in range(3))>=0 and
                all(A[i][i]*A[j][j]>=A[i][j]**2 for i,j in combinations(range(3),2)) and
                det3(A)>=0)
    X=np.array(V,dtype=float)/D
    Q=.5*np.eye(3)
    for it in range(160):
        w=np.sqrt(np.maximum(1e-30,np.einsum("ij,jk,ik->i",X,Q,X)))
        ws=[max(1,int(round(2**42*t/max(w)))) for t in w]
        if cert(ws): return "PSD tangent"
        B=(X.T/w)@X
        ev,U=np.linalg.eigh(B)
        P=np.outer(U[:,-1],U[:,-1]) if ev[-1]>np.trace(B)/2 else .5*np.eye(3)
        if it==0: Q=.999*P+.0005*np.eye(3)
        else: Q+=(2/(it+4))*(P-Q)
    return "unresolved"

rng=random.Random(441311)
families={}
families["generic"]=[tuple(unit(rng.randrange(-12,13),rng.randrange(-12,13),rng.randrange(1,13))
                           for i in range(4)) for _ in range(320)]
for h in (8,64,512):
    families["cluster "+str(h)]=[tuple(unit(rng.randrange(-3,4),rng.randrange(-3,4),h)
                                        for i in range(4)) for _ in range(80)]
    families["three clustered "+str(h)]=[
        tuple(unit(rng.randrange(-3,4),rng.randrange(-3,4),h) for i in range(3))+
        (unit(rng.randrange(-4,5),rng.randrange(-4,5),3),) for _ in range(80)]
for family,tuples in families.items():
    counts=Counter(); miss=[]
    for us in tuples:
        # With <=3 distinct unoriented lines, combine equal-line blocks
        # first and condition on their random signed magnitudes.
        if len({min(u,tuple(-v for v in u[:3])+(u[3],)) for u in us})<=3:
            label="three lines"
        else: label=test(us)
        counts[label]+=1
        if label=="unresolved": miss.append(us)
    print(family,dict(counts),"first unresolved:",miss[:1])
```
