```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial, prod
import sympy as sp

# A rank-independent tail certificate. Work with W_L/W_0. Only the
# unit-jump derivatives remain signed after the mixed residue correction.
# This test deliberately does not extrapolate the rank-7 flow caps.
@cache
def H(n):
    return sum((F(1,i) for i in range(1,n+1)),F(0))

def geometry(N):
    r=len(N)
    p=[prod(F(n+1-m,n-m) for m in N if n!=m) for n in N]
    A=sum(N)+comb(r,2)
    assert min(p)>=0 and sum(p)==r and sum(n*v for n,v in zip(N,p))==A
    return p,A

# In the Q'-rescaled Lagrange basis the translation matrix is
# T(s)[j,i]=Q(N_i+s)/((N_i+s-N_j)Q'(N_i)), with removable poles filled.
# Its column evaluated at d+s is exp(s*D) times its column at d,
# where D=T'(0) has induced column-sum norm <=3*H_r.
def trans(N,s):
    return [[F(prod(n+s-y for y in N if y!=m),
               prod(n-y for y in N if y!=n)) for n in N] for m in N]

def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def check_translation(N):
    p,A=geometry(N)
    h=H(len(N))
    n=len(N)
    deriv=[[sum((F(1,m-y) for y in N if y!=m),F(0))
            if m==x else F(1,x-m) for x in N] for m in N]
    assert max(map(lambda col:sum(map(abs,col)),zip(*deriv)))<=3*h
    base=trans(N,1)
    mat=base
    for d in (1,2,3):
        assert mat==trans(N,d)
        mass=sum(x**d*sum(map(abs,col)) for x,col in zip(N,zip(*mat)))
        # Contour at |z-N_i|=1/2. Telescope Q(z+d)/Q(z) into d copies of
        # Q(v+1)/Q(v)=1+sum p_j/(v-N_j). For v=N_i+l+epsilon,
        # sum_i 1/|v-N_j| <= 2+4h and |N_i+l-N_j|/|v-N_j|<=2.
        # Consequently sum_i N_i(1+sum_j p_j/|v-N_j|)
        # <=sum_i N_i+(2+4h)A+2*r^2 <=(5+4h)A. The same holds with
        # each denominator replaced by its minimum over the circle.
        # The remaining factor 1/(z+d-N_j), summed over j and multiplied
        # by the radius, costs <=1+2h. Sum of products <= product of sums.
        assert mass<=(1+2*h)*((5+4*h)*A)**d,(N,d,mass)
        mat=mm(base,mat)

@cache
def beta(n,d):
    if d<0 or d>=n: return F(0)
    if n==1: return F(1)
    return ((1+F(d,n-1))*beta(n-1,d)
            +(1+F(d-1,n-1))*beta(n-1,d-1))

def allocations(r,L):
    if r==1:
        yield (L,)
    else:
        for i in range(L+1):
            for d in allocations(r-1,L-i):
                yield (i,)+d

def delta(N):
    return prod(y-x for x,y in combinations(N,2))

def layers(N):
    dv=delta(N)
    return [sum(F(delta(tuple(n+d for n,d in zip(N,ds))),dv)
                *prod(beta(n,d) for n,d in zip(N,ds))
                for ds in allocations(len(N),L)) for L in range(5)]

def time_lower(N):
    # At common time -tau choose at most one jump. Active paths are a
    # suffix of the ordered paths. At each legal intermediate endpoint Y,
    # sum of its unit-shift Vandermonde ratios over this suffix is at
    # least its size: internal ratios are nonnegative and sum to the
    # suffix size; every cross factor is >=1. Enforcing strict endpoint
    # order at each time gives disjoint families in the p=1 path expansion.
    # Every normalized individual step weight (n+d)/n is >=1.
    v=[1,0,0,0,0]
    for tau in range(N[-1]-1,0,-1):
        m=sum(n>tau for n in N)
        for k in range(4,0,-1):
            v[k]+=m*v[k-1]
    return v

cases={v for r in range(2,7) for v in combinations(range(1,10),r)}
for r in (4,7,8,10,12):
    for M in sorted({r,2*r,3*r+1,40}):
        cases.update((tuple(range(M-r+1,M+1)),tuple(range(1,r))+(M,),
                      tuple(1+(M-1)*i//(r-1) for i in range(r))))
least=None
for N in sorted(cases):
    w=layers(N)
    v=time_lower(N)
    assert all(x>=y for x,y in zip(w,v)),(N,w,v)
    if v[4]:
        least=min(least or (w[4]/v[4],N),(w[4]/v[4],N))
for N in ((1,2,4,7),(2,3,4,7,8,9),(1,2,3,4,5,6,7,8),
          (2,4,8,13,16,19,23,26),(1,2,3,4,5,6,7,8,9,10,11,40)):
    check_translation(N)
print("exact time-layer checks",len(cases),"least W4/e4(active counts)",least,flush=True)

# For sum N_i-r=X>=6r we have A<=13X/6. The elementary symmetric
# lower bound from distinct times is W4>=X(X-r)(X-2r)(X-3r)/24.
# For M>=128 the condition X>=6r always holds (use r>=13 or M-1>=127).
# Bound all the remaining derivatives of grouped W_L at once: at p=1,
# beta[n,d]<= (n*U)^d/d! by Newton, U=H_M-1. Its kth Taylor weight
# relative to its constant is <=(d*U)^k/k! by differentiating paths.
# Use the translation bound on each moved column of the determinant
# (the other columns are coordinate vectors). The coefficient for s
# moved columns is the ordered composition sum divided by s!, yielding
# the first three Touchard polynomials divided by L!.
def loss(q):
    # 2^q <= M < 2^(q+1); both U and H_r <= q+2.
    u=h=q+2
    K=1+2*h
    C=F(13,6)*(5+4*h)*u
    g=u+3*h
    cap=[1,C*K,C**2*(K+K**2)/2,C**3*(K+3*K**2+K**3)/6]
    def jet(L,k):
        return cap[L]*(L*g)**k/factorial(k)
    # X^3, X^2, X losses. For r>=4 all undifferentiated unit layers
    # have nonnegative prefactors; the mixed correction is positive.
    return (jet(3,1)+jet(2,1)+jet(1,1)/2,
            jet(2,2)+jet(1,2),jet(1,3))

def ok(q):
    x=2**q-1
    a,b,c=loss(q)
    # X>=6r gives W4 >= 5 X^4 /432.
    return F(5,432)*x > a+b/x+c/x**2

q0=next(q for q in range(7,201) if ok(q))
z=sp.Symbol("z")
polys=[sp.Poly(p,z) for p in loss(z)]
assert all(min(p.all_coeffs())>=0 and p.degree()<=10 for p in polys)
assert (1+F(1,q0))**10<2
# X_min at least doubles in each next shell; the RHS grows by less
# than a factor 2 because each polynomial has degree <=10 and is
# coefficientwise nonnegative. Hence ALL subsequent shells pass.
print("first certified dyadic tail exponent",q0,"M >=",2**q0,
      "loss polynomial degrees",[p.degree() for p in polys],
      "previous shell passed?",ok(q0-1),flush=True)

# The X bound also certifies many ranks below that maximum, uniformly
# over every shape at given (r,M). X_min = M-1 + binom(r-1,2).
def certified(r,M):
    X=M-1+comb(r-1,2)
    if X<6*r:return False
    a,b,c=loss(M.bit_length()-1)
    return F(5,432)*X > a+b/X+c/X**2
for q in range(10,q0+1,10):
    M=2**q
    if not certified(M,M):
        print("M=2^"+str(q),"no uniform rank slice from coarse bound")
        continue
    lo,hi=4,M
    while lo<hi:
        mid=(lo+hi)//2
        if certified(mid,M): hi=mid
        else:lo=mid+1
    print("M=2^"+str(q),"all ranks >=",lo,"certified by X_min")
```
