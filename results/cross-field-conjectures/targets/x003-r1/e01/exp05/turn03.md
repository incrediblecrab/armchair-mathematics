```python
from fractions import Fraction as F
from itertools import product
from math import floor, ceil
import numpy as np

# Recheck the exterior with STRICT pruning, so a discarded box cannot
# contain even an equality point. The eight inner boxes were handled in turn 2.
E = list(product((-1, 0, 1), repeat=2))
R = [(a,b,abs(5*a+b)+abs(7*b-3*a))
     for a in range(15) for b in range(-10,11)
     if (a or b>0) and abs(5*a+b)+abs(7*b-3*a)<=76]
boxes = np.array([(i,j,l) for i,j,l in product(range(19),range(38),range(3,16))
                  if not (16<=i<=17 and 10<=j<=11 and 5<=l<=6)], dtype=np.int64)
children = np.array(list(product(range(2),repeat=3)), dtype=np.int64)
exterior_bound = F(0)
for depth in range(7):
    N = 2**depth
    D = 228*N
    i,j,l = boxes.T
    x,y,z = 3*(2*i+1),3*(2*j+1),19*(2*l+1)
    lo,hi = z-19,z+19
    pu = np.full(len(i),8*D,dtype=np.int64)
    for k in range(1,17):
        u,v = (k*x+D//2)%D-D//2,(k*y+D//2)%D-D//2
        for e,f in E:
            s,t = u+e*D,v+f*D
            pu = np.minimum(pu,abs(7*s+3*t)+abs(5*t-s)+k*(hi+42))
    qu = np.full(len(i),38*D,dtype=np.int64)
    for a,b,A in R:
        dist = abs((a*x+b*y+D//2)%D-D//2)
        qu = np.minimum(qu,A*lo+38*np.minimum(D//2,dist+3*(a+abs(b))))
    num,den = pu*qu,38*D*lo
    keep = num>=3*den
    exterior_bound = max(exterior_bound, max((F(int(n),int(d)) for n,d in
                                               zip(num[~keep],den[~keep])),default=F(0)))
    print("exterior depth, tested, unresolved:",depth,len(i),int(keep.sum()))
    if not keep.any():
        print("Strict upper bound certificate on exterior: product <=",exterior_bound)
        break
    boxes = (2*boxes[keep,None,:]+children).reshape(-1,3)
else:
    print("Strict exterior certificate incomplete.")

# Determine which points of the segment between the two maximizing local
# test points give actual equality. Its layer is (4+s,1+s,1-s).
# Throughout 0<=s<=1/8 the vector with (c,d,k)=(-1,-1,2) gives P<=6h,
# and the dual vector with (a,b,m)=(0,1,0) gives Q<=1/2.
L,U = F(0),F(1,8)
constraints = []
# Each gap is B+M*s + sum |b+m*s| and must be nonnegative for equality.
# A vector shorter than 6h must have k<6 and |c+k*w1|<=30/38,
# |d+k*w2|<=42/38 by applying H^{-1} to its horizontal projection.
for k,c,d in product(range(7),range(-8,3),range(-8,3)):
    if (k,c,d)!=(0,0,0):
        constraints.append((("P",c,d,k),k-6,6-k,
                            [(7*c+3*d+4*k,k),(-c+5*d+k,k)]))
# A dual vector with Q<1/2 must have A <= floor(19/(7/8)) = 21.
for a,b,A in R:
    if A>21:
        continue
    B,M = 17*a+11*b,2*a+8*b
    v0,v1 = F(B,38),(B+M*U)/38
    for m in range(floor(min(v0,v1)),ceil(max(v0,v1))+1):
        constraints.append((("Q",a,b,m),A-19,-A,[(B-38*m,M)]))

def gap(C,s):
    _,B,M,terms=C
    return B+M*s+sum(abs(b+m*s) for b,m in terms)

cuts={L,U}
for C in constraints:
    local=sorted({L,U}|{-F(b,m) for b,m in C[3] if m and L<-F(b,m)<U})
    cuts.update(local)
    for x,y in zip(local,local[1:]):
        gx,gy=gap(C,x),gap(C,y)
        if gx*gy<0:
            cuts.add(x+(y-x)*gx/(gx-gy))
cuts=sorted(cuts)
good=lambda s: all(gap(C,s)>=0 for C in constraints)
pieces=[(x,x) for x in cuts if good(x)]
for x,y in zip(cuts,cuts[1:]):
    if good((x+y)/2):
        pieces.append((x,y))
merged=[]
for x,y in sorted(pieces):
    if merged and x<=merged[-1][1]:
        merged[-1]=(merged[-1][0],max(y,merged[-1][1]))
    else:
        merged.append((x,y))
print("Actual equality intervals on the candidate segment:",merged)
for x,y in merged:
    print("right endpoint (w1,w2,h; systoles):",
          (F(17,38)+y/19,F(11,38)+4*y/19,1-y,6*(1-y),1/(2*(1-y))))
    if y<U:
        after=(y+cuts[cuts.index(y)+1])/2
        print("vectors breaking equality immediately to its right:",
              [C[0] for C in constraints if gap(C,y)==0 and gap(C,after)<0])
```
