```python
from itertools import combinations
from functools import reduce
from math import gcd, lcm
import numpy as np
import sympy as sp

# Necessary inequalities from the rank-two intervals of flags.
# At q=2 these include all 10 rows reported in turn 1.
def data(q):
    g=q*q+q+1
    return (q**4*g,q+1),(q**6,q*q*(q+1)*g,1),(g-1,q*q,q)
def invariants(q,v):
    a,h,j,x,y,z=v
    H,L,b=data(q)
    s=(a-(b[0]+1)*h,a-q*q*h-j,a-(q+1)*j)
    vol=a**3-sum(n*t**3 for n,t in zip(H,(h,j)))
    six=(a-1)*(a-2)*(a-3)-sum(n*t*(t-1)*(t-2) for n,t in zip(H,(h,j)))
    for n,c,t,s0 in zip(L,b,(x,y,z),s):
        w=s0+c*t
        vol-=n*(3*w*t*t-c*t**3)
        six-=n*(3*(w-1)*t*(t-1)-c*t*(t-1)*(t-2))
    return vol,six

def bounds(q):
    g=q*q+q+1
    return [(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1),
            (0,1,0,-q,-1,0),(0,1,0,0,-q-1,0),
            (0,0,1,0,-g,0),(0,0,1,0,-q*q,-1),
            (1,-g,0,g-1,0,0),(1,-q*q,-1,0,q*q,0),
            (1,0,-q-1,0,0,q)]
def rays(q):
    R=sp.Matrix(bounds(q))
    out=set()
    for I in combinations(range(R.rows),5):
        N=R[list(I),:].nullspace()
        if len(N)!=1 or not N[0][0]: continue
        v=N[0]/N[0][0]
        if min(R*v)<0: continue
        v=v*int(lcm(*(int(t.q) for t in v)))
        out.add(tuple(map(int,v)))
    return sorted(out)
for q in (2,3,5):
    rs=rays(q)
    print("q, primitive ray count, non-big rays with (D^3,-6chi):",
          q,len(rs),[(v,invariants(q,v)) for v in rs if invariants(q,v)[0]<=0])
    if q==2: print("q=2 rays:",rs)

# Exact outer-cone search. For fixed a,h,j,y the worst signed Euler
# is at x=floor((h-y)/q), z=j-q²y. Indeed increasing t by 1
# changes -chi by -N*t*(s+(k-1)*t+(k-1)-1), nonpositive on w>=0.
# If an endpoint is negative we reopen that box rather than assuming
# that the endpoint itself is big. Use int64 only at the small limits below.
for q,A in [(2,160),(3,150),(4,160),(5,175),(7,175)]:
    g=q*q+q+1
    boxes=neg=0
    best=None
    by_a={}
    for a in range(1,A+1):
        for h in range(a*q//(q*g-(g-1))+1):
            for y in range(h//(q+1)+1):
                x=(h-y)//q
                if a<g*h-(g-1)*x: continue
                jmax=min(a-q*q*(h-y),a-q**3*y)
                if jmax<g*y: continue
                j=np.arange(g*y,jmax+1,dtype=np.int64)
                z=j-q*q*y
                V,F=invariants(q,(a,h,j,x,y,z))
                assert np.all(F%6==0)
                boxes+=len(j)
                if (F<0).any():
                    for J,Z in zip(j[F<0],z[F<0]):
                        for X in range(x+1):
                            if a-g*h+(g-1)*X<0: continue
                            for Z0 in range(int(Z)+1):
                                if a-(q+1)*int(J)+q*Z0<0: continue
                                v=(a,h,int(J),X,y,Z0)
                                vv,ff=invariants(q,v)
                                if vv>0 and ff<0:
                                    neg+=1
                                    if neg<=3: print("negative outer-cone candidate:",q,v,vv,ff//6)
                # Record lower envelope with genuinely varying line heights,
                # all three positive, and a big endpoint.
                ok=(V>0)&(x>0)&(y>0)&(z>0)&(x!=y)&(z!=x)&(z!=y)
                if ok.any():
                    i=int(np.flatnonzero(ok)[np.argmin(F[ok])])
                    rec=(int(F[i])//6,(a,h,int(j[i]),x,y,int(z[i])),int(V[i]))
                    if best is None or rec<best: best=rec
                    if a in (64,128,A): by_a[a]=min(by_a.get(a,rec),rec)
    print("q, a limit, feasible endpoint boxes, big negatives:",q,A,boxes,neg)
    print("Minimum at all-positive pairwise-distinct big endpoints:",best,
          "fixed-a minima:",by_a)
```
