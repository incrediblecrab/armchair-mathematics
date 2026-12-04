```python
from math import comb
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from bisect import bisect_left, bisect_right

# Axial symmetric broadcaster: T=a*diag(t,t,1), a=2/(2+t*t).
# Strong axis z is a cube vertex. u0=z; three tilted trine axes have
# longitudinal component P/D and transverse component sqrt(2)*Q/D.
# sqrt(3)*D*(T^T sum k_g u_g)_j / a = I + t*B.
@lru_cache(None)
def binom(m):
    return [(2*j-m,comb(m,j)) for j in range(m+1)]

@lru_cache(None)
def prefix(m):
    mass, moment = [0], [0]
    for k,w in binom(m):
        mass.append(mass[-1]+w)
        moment.append(moment[-1]+k*w)
    return mass,moment

@lru_cache(maxsize=8192)
def coordinate(m0,mj,mrest,P,Q,D):
    mass,mom=prefix(m0)
    z=[D*k for k,w in binom(m0)]
    A=B=0
    events=Counter()
    for j,wj in binom(mj):
        for r,wr in binom(mrest):
            c,b,w=P*(j+r),Q*(2*j-r),wj*wr
            lo,hi=bisect_left(z,-c),bisect_right(z,-c)
            A+=w*(c*(mass[-1]-2*mass[lo])-2*D*mom[lo])
            B+=w*(b*(mass[-1]-mass[hi]-mass[lo])+abs(b)*(mass[hi]-mass[lo]))
            if not b:
                continue
            left,right=sorted((-c,-c-b))
            for s in range(bisect_right(z,left),bisect_left(z,right)):
                i=z[s]+c
                events[F(-i,b)]+=2*w*(mass[s+1]-mass[s])*abs(b)
    return A,B,events

def examine(m0,ms,h):
    n=m0+sum(ms)
    f,e=h.numerator,h.denominator
    D,P,Q=e*e+2*f*f,e*e-2*f*f,2*e*f
    H=3*D*2*n*comb(n-1,(n-1)//2)  # 3 D 2^n beta_n
    A=B=0
    ev=Counter()
    for m in ms:
        a,b,c=coordinate(m0,m,sum(ms)-m,P,Q,D)
        A+=a; B+=b; ev.update(c)
    # Exact maximum of the sign-equivalent quadratic on every affine piece.
    knots=sorted(set(ev)|{F(1,4),F(1,2),F(1)})
    left=F(0)
    best=None
    samples={}
    for right in knots:
        t=max(left,min(right,F(B,H)))
        gap=(2*(A+t*B)-(2+t*t)*H)/H
        if best is None or gap>best[0]:
            best=(gap,t)
        if right in (F(1,4),F(1,2),F(1)):
            samples[right]=2*(A+right*B)/((2+right*right)*H)
        slope=ev[right]
        delta=right*slope
        assert delta.denominator==1
        A-=int(delta); B+=slope
        left=right
    return best,samples

tot=eq=above=0
sample_best={}
overall=None
for ms in combinations_with_replacement(range(1,9),3):
    if sum(ms)>12:
        continue
    for m0 in (0,1,2,3,4,5,8,15,16,31,32,63,64,127,128,511,512):
        if m0+sum(ms)<4:
            continue
        for h0 in (F(1,12),F(1,6),F(1,4),F(1,3),F(1,2),F(2,3),F(1)):
            for h in (h0,-h0):
                (gap,t),samples=examine(m0,ms,h)
                spec=(m0,ms,h)
                tot+=1; eq+=gap==0; above+=gap>0
                if overall is None or gap>overall[0]:
                    overall=(gap,t,spec)
                for s,ratio in samples.items():
                    if s not in sample_best or ratio>sample_best[s][0]:
                        sample_best[s]=(ratio,spec)
print("cube: continuous t in [0,1]; families, tangent, crossing:",tot,eq,above)
print("largest normalized quadratic excess, t, (m0,ms,h):",overall)
for s in sorted(sample_best):
    print("t, largest E[h_C]/beta_n, parameters:",s,sample_best[s])
```
