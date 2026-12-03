```python
from collections import Counter
from itertools import product
from ctypes.util import find_library

# λ is the dominant representative of the translation vector. Write an
# alcove as t_(f λ) f g, with λ + g(p) dominant for an interior point p.
# Its length is 10λ1+6λ2+length(f)-length(g), by counting separating mirrors.
I=(1,0,0,1)
S=((-1,0,3,1),(1,1,0,-1))
def mm(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def row(v,m):
    a,b,c,d=m
    return (v[0]*a+v[1]*c,v[0]*b+v[1]*d)
def dot(a,b):
    return sum(i*j for i,j in zip(a,b))
W=[I]; ln={I:0}
for x in W:
    for s in S:
        y=mm(x,s)
        if y not in ln:
            W.append(y); ln[y]=ln[x]+1
R=[m for m in W if ln[m]%2]
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
perp={r:next(u for u in roots if row(u,r)==u) for r in R}
inv={m:next(k for k in W if mm(k,m)==I) for m in W}
assert len(W)==12 and len(R)==6
# For x <= w the translation of x belongs to conv(W_fin * translation(w)):
# a descending noncentral reflection folds the translation vector to a point
# on the segment from that vector to its finite reflection. Central reflections
# preserve its orbit. Thus λ_w-λ_x=c1 α1^∨+c2 α2^∨ with ci>=0 integers.
# The length formula gives 2(c1+c2)<=H+12; same bound for any subpair.
H=10
M=(H+12)//2
def cv(i,j):
    return (2*i-j,-3*i+2*j)
# For an edge x->y write η=λ_y-λ_x and r=linear(y x^-1).
# The exact incidence test is β f_x λ_x = β f_y (λ_x+η),
# where β r=β. The affine shifts along a coroot are integral since
# each coroot is primitive in this G2 lattice.
forms=Counter(); cap=[2*M,2*M]; templates=0
for f,F,r in product(W,W,R):
    b=perp[r]; lo=row(b,f); hi=row(b,F)
    v=(hi[0]-lo[0],hi[1]-lo[1])
    assert v[0]*v[1]>=0
    for m in range(M+1):
        # g_y = F^-1 r f g_x.
        D=mm(inv[F],mm(r,f))
        if not any(1 <= 2*m+ln[F]-ln[mm(D,g)]-ln[f]+ln[g] <= H for g in W):
            continue
        for i in range(m+1):
            eta=cv(i,m-i)
            rhs=-dot(hi,eta)
            if v==(0,0):
                if rhs==0: templates+=1
                continue
            sign=1 if max(v)>0 else -1
            a,b=v[0]*sign,v[1]*sign
            k=rhs*sign
            if k<0: continue
            # λ_x and λ_x+η both dominant.
            l1=max(0,-eta[0]); l2=max(0,-eta[1])
            if a*l1+b*l2>k: continue
            forms[a,b]+=1
            templates+=1
            # λ_w = λ_x+η+δ_y, ht(δ_y) <= M-m.
            if a: cap[0]=max(cap[0],(k-b*l2)//a+eta[0]+2*(M-m))
            if b: cap[1]=max(cap[1],(k-a*l1)//b+eta[1]+2*(M-m))
print("finite orientations",len(W),"primitive fixed covectors",sorted(perp.values()))
print("H",H,"max height of dominant displacement",M)
print("potential edge templates (before restricting both alcove orientations)",templates)
print("unsigned equation normals",sorted(forms))
print("dominance/equality clipping: independently replace A,B above caps by cap+1",cap)
print("C libraries",{s:find_library(s) for s in ("isl","z3")})
```
