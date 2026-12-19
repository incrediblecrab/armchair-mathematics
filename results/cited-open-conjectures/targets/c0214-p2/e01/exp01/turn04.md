```python
from math import comb
from itertools import combinations
import sympy as sp

def C(n, k):
    if k < 0:
        return 0
    return comb(n,k) if n >= 0 else (-1)**k * comb(k-1-n,k)

# B(t,p) counts fillings whose northeast entry is <=p.
# The path for row i takes its east steps at height entry+i.
# For diagonal rows 2,3,4 discard the first east step and sum
# over the strictly increasing starting heights at horizontal coordinate 1.
def path_count(r, t, p):
    end = [(4*r,p+1), (3*r,t+2), (2*r,t+3), (r,t+4)]
    def path(start, end):
        dx,dy = end[0]-start[0],end[1]-start[1]
        return C(dx+dy,dx) if min(dx,dy)>=0 else 0
    fixed = [path((2*r,2),e) for e in end]
    heights = range(3,t+5)
    free = {s:[path((1,s),e) for e in end] for s in heights}
    return sum(int(sp.Matrix([fixed]+[free[s] for s in S]).det())
               for S in combinations(heights,3))

def ideal_count(r,t,p):
    lam = (4*r,3*r,2*r,r)
    states = [(a,b,c,d)
              for a in range(2*r,4*r+1)
              for b in range(min(3*r,a-1)+1)
              for c in range(min(2*r,max(0,b-1))+1)
              for d in range(min(r,max(0,c-1))+1)]
    f = {s:int(s==(2*r,0,0,0)) for s in states}
    for k in range(1,t+1):
        for j in range(4):
            for s in states:
                u=s[:j]+(s[j]-1,)+s[j+1:]
                f[s] += f.get(u,0)
        if k==p:
            for s in states:
                if s[0]<4*r:
                    f[s]=0
    return f[lam]

for r in (2,3):
    for t in (2,4,6):
        for p in (1,t//2,t):
            assert path_count(r,t,p)==ideal_count(r,t,p)
print("LGV counts agree with the order-ideal counts at all selected (r,t,p).")

# At t=0 the three lower endpoint columns have values
# (0,0), (1,0), (r,1) on heights (3,4).
# The fixed path's surviving cofactors give -K134+K124.
# Here K1ab=M1a*S_b-M1b*S_a+S_1*Mab is the summed 3x3 minor.
def B0(r,p):
    def f(j,z):
        L=(5-j)*r
        return C(L-1+j-z,L-1)
    def G(j,z):
        return f(j,z)+2*sum(f(j,s) for s in range(3,z))
    return sum(C(4*r-1+p+1-z,4*r-1) *
               (-1-G(4,z)+(r+1)*G(3,z)-(r+1)*G(2,z))
               for z in range(3,p+2))

def from_B0(r):
    vals=[B0(r,p)-B0(r,p-1) for p in range(1,8*r+2)]
    out=[]
    while vals:
        out.append((-1)**len(out)*vals[0])
        vals=[b-a for a,b in zip(vals,vals[1:])]
    while out and not out[-1]:
        out.pop()
    return out

# Check the continuation directly, extrapolating only from t>=p.
for p in (1,3,6):
    r=2
    vals=[ideal_count(r,t,p) for t in range(p,p+8*r+1)]
    b=0
    for j in range(8*r+1):
        b+=C(-p,j)*vals[0]
        vals=[v-u for u,v in zip(vals,vals[1:])]
    assert b==B0(r,p)
    print("r=2: B(0,%d)=%d" % (p,b))

# Symbolic generating-function calculation, with Y standing for x^(r-1).
# The generating series of f_j(3+k) after u=-x/(1-x) are f2,f3,f4 below.
x,Y,R=sp.symbols('x Y R')
u=-x/(1-x)
f2=(1-x)*x**2*Y**3
f3=1-x**2*Y**2
f4=R+u-u*x*Y
W=-(1-x)+(1-2*x)*(-f4+(R+1)*(f3-f2))
N=1+(1-2*x)*Y*(1+(R+1)*(1-x)*Y+(R+1)*(1-x)**2*Y**2)
assert sp.cancel(-(1-x)*W/x**2-N)==0
# Q=N/(1-x)^2. The first fraction is sum_{i=0}^{r-2}(i+1)x^i
# and the second is (r+1) sum_{i=r-1}^{2r-3} x^i.
positive_Q = ((1-R*Y+(R-1)*x*Y)/(1-x)**2
              +(R+1)*Y*(1-Y)/(1-x)
              +(R+1)*(2*Y**2*(1-x*Y)+Y**3))
assert sp.cancel(positive_Q-N/(1-x)**2)==0
for r in (2,3,5,9,15):
    A=sp.Poly(x**3*(1-x)**(4*r-4)*N.subs({Y:x**(r-1),R:r}),x)
    coeff=from_B0(r)
    assert coeff==[int(a) for a in reversed(A.all_coeffs())]
    print("exact kernel formula matches all coefficients for r",r,"degree",A.degree())
print("symbolic identity: A=x^3(1-x)^(4r-2)*positive_Q")
```
