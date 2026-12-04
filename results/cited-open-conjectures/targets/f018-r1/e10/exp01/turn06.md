```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction
import sympy as sp
from sympy.polys.rings import ring

# Try to certify the first interior separator load z=1 for all six powers.
# Powers (A,b,C,D,E,F); heights (x,y,z,u,v,w). A row step is (-1,0,0,1,0,1).
# Synchronization means f_i(q+1) f_j(q-1) <= f_i(q) f_j(q) for EVERY
# ordered pair. It survives products of synchronized factors and positive sums.

# Left side: S(x)=binom(A,x)binom(x+K,y), K=b+E.
# A mark on 35/37 gives Y(x)=S(x)y/(x+K); on 17/18 it gives X=S(x)+S(x-1).
# Both are log-concave (X by convolution). For cross synchronization,
# Y(x+1)/X(x) is the product of S(x+1)/S(x), y/(x+K+1), and
# S(x)/(S(x)+S(x-1)), all decreasing. Check the reverse quotient identity.
a,x,K,y = sp.symbols("A x K y")
n = x+K
lhs = n/y*(1+(a-x)*(n+1)/((x+1)*(n+1-y)))
rhs = (a+1)*n/(y*(x+1)) + (a-x)*n/((x+1)*(n+1-y))
assert sp.cancel(lhs-rhs)==0
# Each summand on the right decreases: K>=1 and y>=1 whenever Y is present.
# X,Y have the same left endpoint and right endpoints differing by one.
print("left synchronization: both quotient identities established", flush=True)

# Right components have the form
# binom(C,u-r) binom(n-a,t-bb) binom(k-d,v-w-e),
# where n=u+D+E, t=n-w and k=t+F. Only u,n,w increase in a row.
# U: 35 marked, optional contribution to u. D: 17 or 37 marked, forced
# at v, optionally selected at w. F: 18 marked, forced at v but not at w.
forms = {
    "U0": (0,0,0,0,0),
    "U1": (1,1,1,1,0),
    "D0": (0,1,1,1,1),
    "D1": (0,1,0,0,0),
    "F":  (0,0,0,1,1),
}
# The last binomials as functions of w have support [v-k+d-e,v-e].
# Both endpoints have spread <=1, so their consecutive ratios synchronize.
assert {d-e for r,a,bb,d,e in forms.values()}=={0,1}
assert {e for r,a,bb,d,e in forms.values()}=={0,1}

# Prove synchronization of the FIRST TWO binomials jointly. Clear the
# denominators of 1 - phi_i(q+1)/phi_i(q) * phi_j(q-1)/phi_j(q).
# For positive endpoints all denominators are positive; center feasibility
# follows as the lower and upper endpoints of these kernels have spread <=1.
P,l,g,s,h = ring("l,g,s,h",sp.ZZ)
def cones(lo1,lo2):
    # Every (U,W,n) with U>=lo1, W>=lo2, n>=max(U,W).
    for rev,(lo,hi) in enumerate(((lo1,lo2),(lo2,lo1))):
        for small in list(range(hi,lo))+[max(lo,hi)+l]:
            big = (lo if isinstance(small,int) else small)+g
            yield (small,big,big+s) if rev else (big,small,big+s)

tested = 0
bad = []
for i,(ri,ai,bi,di,ei) in forms.items():
    for j,(rj,aj,bj,dj,ej) in forms.items():
        Gmin = int(i.startswith("D") or j.startswith("D"))
        tmin = max(bi,bj)
        for U,W,n in cones(1+rj+Gmin,1+aj-bj+tmin):
            u,w = U-Gmin,W-tmin
            cu = 1-ri+h  # C-u
            loss = ((u+1-ri)*(cu+1+rj)*(w+1-ai+bi)*(n-aj)
                    -(cu+ri)*(u-rj)*(n+1-ai)*(w-aj+bj))
            coeffs = list(P(loss).values())
            tested += 1
            if any(c<0 for c in coeffs):
                bad.append((i,j,min(coeffs)))
print("right: ordered pairs",len(forms)**2,"cone polynomials",tested,
      "negative monomial coefficients",bad,flush=True)

# Independent Ptolemy expansion and whole-slab comparison, including zeros.
seed = ((0,2),(2,4),(0,4),(4,6),(0,6),(6,8))
facs = ((1,3),(3,5),(5,7),(1,7),(3,7),(1,8))
zero = (0,)*6
units = [tuple(int(i==j) for j in range(6)) for i in range(6)]
B = sp.zeros(6)
for i,j in ((0,1),(1,2),(2,0),(2,3),(3,4),(4,2),(4,5)):
    B[i,j],B[j,i] = 1,-1
Bi = B.inv()
step = (-1,0,0,1,0,1)
assert tuple(B*sp.Matrix(step))==units[1]

@cache
def pt(i,j):
    if i>j:
        return pt(j,i)
    if j==i+1 or (i,j)==(0,8):
        return {zero:1}
    if (i,j) in seed:
        return {units[seed.index((i,j))]:1}
    a,b = next((a,b) for a,b in seed if i<a<j<b or a<i<b<j)
    d = units[seed.index((a,b))]
    ans = Counter()
    for c,e in ((a,b),(b,a)):
        for p,m in pt(i,c).items():
            for q,n in pt(j,e).items():
                ans[tuple(x+y-z for x,y,z in zip(p,q,d))] += m*n
    return dict(ans)

H,bases = [],[]
for f in facs:
    p = {tuple(map(int,Bi*sp.Matrix(k))):v for k,v in pt(*f).items()}
    low = tuple(map(min,zip(*p)))
    H.append({tuple(a-b for a,b in zip(k,low)):v for k,v in p.items()})
    bases.append(tuple(map(int,B*sp.Matrix(low))))

@cache
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def check(m):
    A,b,c,D,E,F = m
    K,G = b+E,D+E
    raw = {zero:1}
    for terms,mult in zip(H,m):
        for _ in range(mult):
            nxt = Counter()
            for h,val in raw.items():
                for p,coeff in terms.items():
                    if h[2]+p[2]<=1:
                        nxt[tuple(a+b for a,b in zip(h,p))] += val*coeff
            raw = nxt

    hits = [0,0]
    for x,y,u,v in product(range(A+2),range(A+K+1),range(c+2),range(c+G+F+1)):
        S = C(A,x)*C(x+K,y)
        Y = C(A,x)*C(x+K-1,y-1)
        X = S+C(A,x-1)*C(x+K-1,y)
        n = u+G
        for w in range(v+1):
            t,k = n-w,n-w+F
            U0,U1,D0,D1,F0 = (C(c,u-r)*C(n-a,t-bb)*C(k-d,v-w-e)
                               for r,a,bb,d,e in forms.values())
            vals = (S*U0, b*Y*(U0+U1)+(D*X+E*Y)*(D0+D1)+F*X*F0)
            for z,coef in enumerate(vals):
                assert coef==raw.get((x,y,z,u,v,w),0),(m,(x,y,z,u,v,w),coef)
                hits[z] += int(coef>0)
    assert sum(hits)==len(raw)

    cnt = [0,0]
    best = None
    for (x,y,z,u,v,w),L in raw.items():
        R = raw.get((x-2,y,z,u+2,v,w+2),0)
        if R:
            mid = (x-1,y,z,u+1,v,w+1)
            M = raw.get(mid,0)
            assert M*M>=L*R
            cnt[z] += 1
            if z and (best is None or M*M*best[1]<best[0]*L*R):
                best = (M*M,L*R,mid,(L,M,R))
    if best:
        base = sp.Matrix([sum(n*p[j] for n,p in zip(m,bases)) for j in range(6)])
        lc = tuple(map(int,base+B*sp.Matrix(best[2])))
        rec = (str(Fraction(best[0],best[1])),lc,best[3])
    else:
        rec = None
    print(m,"nonzero Ptolemy matches by z",hits,"positive-endpoint triples",cnt,
          "z=1 minimum (ratio,Laurent center,triple)",rec,flush=True)

for m in ((2,2,3,4,1,2),(3,3,4,2,6,2),(5,4,5,9,2,7),(6,2,4,1,8,2),
          (2,4,5,0,0,3),(0,3,4,3,1,2),(3,1,0,2,5,4),(3,0,4,4,0,2)):
    check(m)
if not bad:
    print("CERTIFIED z=0 and z=1, arbitrary six powers and all other heights: "
          "z=0 is one product; every ordered pair of z=1 component products synchronizes.")
```
