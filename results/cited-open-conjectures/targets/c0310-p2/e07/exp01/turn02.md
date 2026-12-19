```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, prod
import sympy as sp

# Isolate the quartic correction containing every +2 or +3 jump:
# C/W0 = (B+1)V - V' + Z - T/2, where primes use p, not jump length.
# V: one +2; Z: one +1 and one +2 (including on the same path);
# T: one +3. All quantities below are normalized by W0.
@cache
def H(n):
    return sum((F(1, k) for k in range(1, n+1)), F(0))

def a(n):
    return n*(H(n)-1)

def b(n):
    return n*(n-1)//2

@cache
def mixed(n):
    if n == 1:
        return F(0)
    k = n-1
    return (1+F(3,k))*mixed(k) + (1+F(1,k))*a(k) + (1+F(2,k))*b(k)

def u(n):
    return F(n*(n-1)*(n+4),12)

def delta(N):
    return prod(y-x for x,y in combinations(N,2))

def ratio(N,i,s):
    return prod(F(N[i]+s-m,N[i]-m) for m in N if m!=N[i])

def slope(N,i,s):
    # Differentiate the product, including factors which vanish at s.
    val, der = F(1), F(0)
    for m in N:
        if m != N[i]:
            q = F(N[i]+s-m,N[i]-m)
            val, der = val*q, der*q+val/(N[i]-m)
    return der

def exact(N):
    r=len(N)
    B=comb(r,2)
    V=Vp=Z=T=F(0)
    dv=delta(N)
    for i,n in enumerate(N):
        R2,R3=ratio(N,i,2),ratio(N,i,3)
        V+=b(n)*R2
        Vp+=((n+1)*a(n)-3*b(n))*R2+2*b(n)*slope(N,i,2)
        Z+=mixed(n)*R3
        T+=u(n)*R3
        for j,m in enumerate(N):
            if i!=j:
                end=list(N)
                end[i]+=1
                end[j]+=2
                Z+=a(n)*b(m)*F(delta(end),dv)
    return (B+1)*V-Vp+Z-T/2

# Symmetric-polynomial residue sums S_k(s) = sum_i x_i^k R_i(s),
# x_i=N_i-1. Use power sums X,Y,U and e_2=(X^2-Y)/2.
r,X,Y,U=sp.symbols('r X Y U')
B=r*(r-1)/2
C3=B*(r-2)/3
C4=C3*(r-3)/4
E=Y/2+(r-sp.Rational(1,2))*X+B+2*C3
def S1(s):
    return X+s*B
def S2(s):
    return Y+s*(r-1)*X+s*s*C3
def S3(s):
    return U+s*((r-1)*Y+(X**2-Y)/2)+s*s*(r-1)*(r-2)*X/2+s**3*C4
R=(11*S3(3)+42*S2(3)+31*S1(3))/24

# The same-path mixed term has the exact simplification
# mixed(n)-a(n)*b(n+1) = -n(n-1)(5n+8)/12.
# Moving +1 before the +2 residue, then combining -T/2, gives
# Z-T/2 = sum_i a(n_i) R_i(1)*(E+x_i+r) - R.
assert all(mixed(n)-a(n)*b(n+1)==-F(n*(n-1)*(5*n+8),12)
           for n in range(1,101))

# R_i(2) <= (r+1)/2 R_i(1): if a unit shift collides R_i(2)<=0;
# otherwise telescope the factors to its left; right factors are <=1.
# This gives multiplier E-1-(r-1)x_i/2 >= 0 for each a(n_i)R_i(1).
# The tangent lower bounds a(n)>=A*x+C follow from a(n+1)-a(n)=H_n.
def bound(A,C):
    return sp.expand((E-1)*(A*S1(1)+C*r)
           -(r-1)*(A*S2(1)+C*S1(1))/2
           +(B+4)*E-(r-1)*X-4*C3-B-R)

A=sp.Rational(3,2)
C=-sp.Rational(1,2)
L=bound(A,C)
def fun(expr):
    p=sp.Poly(expr,r,X,Y,U)
    terms=[(m,F(int(v.p),int(v.q))) for m,v in p.terms()]
    return lambda v:sum(c*prod(t**k for t,k in zip(v,m)) for m,c in terms)

evalL,evalR,evalE=map(fun,(L,R,E))
def symmetric(N):
    xs=tuple(n-1 for n in N)
    r=len(xs)
    v=(r,sum(xs),sum(x*x for x in xs),sum(x**3 for x in xs))
    E0=evalE(v)
    # Exact identity, retaining the non-residue part of V'.
    value=sum(a(n)*(ratio(N,i,1)*(E0+x+r)-(n+1)*ratio(N,i,2))
              for i,(n,x) in enumerate(zip(N,xs)))
    value+=(comb(r,2)+4)*E0-(r-1)*sum(xs)-4*comb(r,3)-comb(r,2)-evalR(v)
    return value,evalL(v)

samples={N for k in range(2,7) for N in combinations(range(1,11),k)}
for m in (12,18,32,64,100):
    for k in range(2,7):
        samples.add(tuple(range(m-k+1,m+1)))
        samples.add(tuple(range(1,k))+(m,))
stats={}
for N in sorted(samples):
    val,lo=symmetric(N)
    assert val==exact(N) and val>=lo,(N,val,lo,exact(N))
    k=len(N)
    D=sum(N)-k+comb(k,2)
    if D<8:
        continue
    rec=stats.setdefault(k,[0,0,0,None,None])
    rec[0]+=1
    rec[1]+=val<0
    rec[2]+=lo<=0
    rec[3]=min(rec[3] or (val,N),(val,N))
    rec[4]=min(rec[4] or (lo,N),(lo,N))
print("r: [tested, negative exact mixed correction, inconclusive lower bound, minima (C/W0,N),(L,N)]")
for k,rec in sorted(stats.items()):
    print(k,rec)

# Certify uniform-in-r tails algebraically in the monomial symmetric basis
# (1,m1,m2,m11,m3,m21,m111). X^2=Y+2*m11, X*Y=U+m21.
P=sp.Poly(L,X,Y,U)
def coeff(x,y,u):
    return P.coeff_monomial(X**x*Y**y*U**u)
assert all(m in [(0,0,0),(1,0,0),(0,1,0),(2,0,0),(0,0,1),(1,1,0)]
           for m,c in P.terms())
symcoeff=[coeff(0,0,0),coeff(1,0,0),coeff(0,1,0)+coeff(2,0,0),
          2*coeff(2,0,0),coeff(0,0,1)+coeff(1,1,0),coeff(1,1,0)]
h=sp.symbols('h')
for k0 in range(2,21):
    pol=[sp.Poly(c.subs(r,k0+h),h) for c in symcoeff]
    if all(all(v>=0 for v in q.all_coeffs()) for q in pol):
        print("all r >=",k0,": coefficients of 24*L in symmetric basis, r=h+",k0)
        print([sp.expand(24*q.as_expr()) for q in pol])
        break
else:
    k0=21
    print("no monomial certificate through r=20")

# For smaller ranks x_i are strictly increasing. Use gaps x_i=i+g0+...+gi.
# If some gap is >=K, shift that gap by K and certify all coefficients >=0.
# Remaining cases have M<=r*K and can be enumerated exactly.
for k in range(2,k0):
    gaps=sp.symbols("g:"+str(k))
    xs=[i+sum(gaps[:i+1]) for i in range(k)]
    Lk=sp.Poly(L.subs({r:k,X:sum(xs),Y:sum(t*t for t in xs),U:sum(t**3 for t in xs)}),*gaps)
    cut=[]
    for i,g in enumerate(gaps):
        for K in range(51):
            # Taylor shift in a single gap, using exact integer/rational binomials.
            new={}
            for m,c in Lk.terms():
                for j in range(m[i]+1):
                    v=m[:i]+(j,)+m[i+1:]
                    new[v]=new.get(v,0)+c*comb(m[i],j)*K**(m[i]-j)
            if all(c>=0 for c in new.values()):
                cut.append(K)
                break
        else:
            cut.append(None)
    print("rank",k,"sufficient cut for each gap",cut)
    if None not in cut and all(v>0 for v in cut):
        from itertools import product,accumulate
        bad=[]
        for gs in product(*(range(v) for v in cut)):
            N=tuple(i+1+s for i,s in enumerate(accumulate(gs)))
            if sum(N)-k+comb(k,2)>=8:
                v,l=symmetric(N)
                if v<=0:
                    bad.append((N,v))
        print("finite box M <=",k+sum(v-1 for v in cut),"nonpositive exact mixed corrections",bad)
```
