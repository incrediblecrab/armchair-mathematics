```python
from fractions import Fraction as F
from functools import lru_cache

# Nonregular rational metric L=diag(7/20,1/2,1/2); longest edge 1.
# Costs below are divided by 2|det L|, so the target is exactly 1.
# Use the two optimal edge cylinders as a starting cover. Tilt cores
# follow the actual longest barycentric fibers, not a fixed quotient mesh.
# Center (k,l) has quotient square
# |s-k(1+x)|, |w-l(1-x)| <= M/(2N), with grid spacing 1/N.
@lru_cache(None)
def saved(M,h):
    # For |x|<=h every point is in at least
    # floor(M/(1+x))*floor(M/(1-x)) cores (including cell boundaries).
    # Saving that many units of edge weight costs the following integral,
    # divided by M². Exact rational slab decomposition.
    breaks={F(0),h}
    for j in range(1, int(M/(1-h))+2):
        t=abs(F(M,j)-1)
        if 0<t<h: breaks.add(t)
    breaks=sorted(breaks)
    ans=F(0); maxmult=0
    for a,b in zip(breaks,breaks[1:]):
        x=(a+b)/2
        mult=(M//(1+x))*(M//(1-x))
        ans+=mult*(b-a)*(2-a-b)
        maxmult=max(maxmult,mult)
    return ans/(M*M),maxmult,len(breaks)-1

def cost(N,M,h):
    # Midpoint lattice inside [-1/2,1/2]^2 plus J outer rows on each side.
    # Their Voronoi domain contains every required center interval.
    J=(M/(2*(1-h))).__ceil__()
    # Physical price=(49/100+k²+l²)^(-1/2). On the inner grid,
    # convexity in z=k²+l² gives the secant between 0 and 1/2.
    # 10/sqrt(99)<101/100 at the latter endpoint. Outside, use 10/7.
    p,q=F(10,7),F(101,100)
    zmean=F(N*N-1,6*N*N)
    inside=p+2*(q-p)*zmean
    fringe=p*(F((N+2*J)**2,N*N)-1)
    return inside+fringe,J

for N in (128,512,2048,8192,32768,131072):
    best=None
    for M in (2,3,4,5,6,8,10,12,16,24,32,48):
        for h in [F(i,32) for i in range(26,32)]:
            s,mult,slabs=saved(M,h)
            c,J=cost(N,M,h)
            # Assign weight 1/maxmult to each core. On each slab the
            # active edge cylinder gets residual weight 1-mult/maxmult.
            # At breaks either neighboring closed slab already suffices.
            excess=(c-s)*M*M/mult
            if best is None or excess<best[0]:
                best=(excess,M,h,J,slabs,mult,c,s)
    e,M,h,J,slabs,mult,c,s=best
    print("N",N,"M",M,"h",h,"J",J,"tilts",(N+2*J)**2,"slabs/side",slabs,
          "fractional cover cost upper",float(1+e))
    if e<0:
        print("certified strict deficit >",(-e*10**6).__floor__(),"/ 10^6;",
              "unit fractional weight 1/",mult,
              "normalized core cost upper",float(c),"edge saving",float(s))
```

