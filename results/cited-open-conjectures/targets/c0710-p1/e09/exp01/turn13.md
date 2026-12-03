```python
from itertools import product
from math import gcd, isqrt, prod
from functools import lru_cache
from sympy import factorint, primerange

# The four earlier Q(sqrt(-2)) covers of the remaining sextet descend
# to Q. A rank-zero invariant or anti-invariant eigenspace can suffice
# even when the sum of the two ranks is >=2.
@lru_cache(None)
def primes(n):
    return tuple(int(p) for p in factorint(abs(n)))

def tidy(A,B):
    for p in primes(B):
        while A%(p*p)==0 and B%(p**4)==0:
            A//=p*p
            B//=p**4
    return A,B

def soluble(d,A,B,p):
    c=B//d
    if p==0:
        return d>0 or c>0 or (A>0 and A*A>4*B)
    def chart(a,c,starts):
        stack=[(r,p,1) for r in starts]
        while stack:
            x,m,k=stack.pop()
            f=(a*x*x+A)*x*x+c
            if not f:
                return True
            n=f
            v=0
            while n%p==0:
                n//=p
                v+=1
            if v%2==0 and (n%8==1 if p==2 else pow(n%p,(p-1)//2,p)==1):
                return True
            if k>=v+(3 if p==2 else 1):
                continue
            if k>=14:
                return True
            stack.extend((x+m*j,m*p,k+1) for j in range(p))
        return False
    return chart(d,c,range(p)) or chart(c,d,(0,))

def alpha(A,B):
    ds=[1,-1]
    for p in primes(B):
        ds += [p*d for d in ds]
    ps=(0,)+tuple(sorted({2,*primes(B),*primes(A*A-4*B)}))
    return sorted(d for d in ds if all(soluble(d,A,B,p) for p in ps))

def descent(A,B):
    A,B=tidy(A,B)
    A2,B2=tidy(-2*A,A*A-4*B)
    u,v=alpha(A,B),alpha(A2,B2)
    return (A,B),u,v,(len(u)*len(v)).bit_length()-3

for A,B in [(-62,1377),(46,1377),(342,44217),(234,44217)]:
    print("base",A,B,flush=True)
    for d in (1,-2):
        model,u,v,ub=descent(d*A,d*d*B)
        print("  eigentwist",d,model,"images bounded by",u,v,"rank <=",ub,flush=True)

# New cover over Q(sqrt(17)) using the two remaining irreducible
# quadratics at the rational-splitting anchors 3,51.  For positive
# u/v=root(51)/root(3) in lowest terms, each norm below is a negative
# square. At odd unramified primes outside 17 a line and its conjugate
# cannot both vanish, so their product has even valuations. Its norm
# is square; its squareclass is rational (z=(z+r)^2/Tr(z+r)).
# It is totally positive; 17 itself is a field square. This leaves 1,2.
M=1549522252122998353200
def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if (y+w)%p==0: return None
        h=(3*x*x+5210*x+10404)*pow(2*y,-1,p)%p
    else:
        h=(w-y)*pow(z-x,-1,p)%p
    X=(h*h-2605-x-z)%p
    return X,(h*(x-X)-y)%p

def mul(n,P,p):
    R=None
    while n:
        if n&1: R=add(R,P,p)
        P=add(P,P,p)
        n//=2
    return R

for p in map(int,primerange(5,500)):
    if 2*3*7*17*53%p==0 or p%8!=5: continue
    Ds=[r for r in range(p) if r*r%p==17%p]
    if not Ds or mul(2*M,(-726%p,31350%p),p) is not None: continue
    a=[(2*(s+r)*(r*s+1))%p for r,s in product(Ds,(1,-1))]
    if all(z and pow(z,(p-1)//2,p)==p-1 for z in a):
        print("real quadratic cover: twist 2 excluded at p",p,"D roots",Ds,
              "twisted residues for s=+/-1",a,"only twist 1 remains",flush=True)
        break

# For linear factors u+D*v and v+eps*D*u, and Q=h*u²+k*v²
# with Q/e a square, take z=(u+D*v)/(v+eps*D*u).
# If line product has squareclass delta then E has X=e*delta*q2*z,
# A=-2*e*delta*D*(h+eps*k), B=(e*delta)^2*(h+17*k)*(17*h+k).
for eps in (1,-1):
    for h,k,e in [(-1,25,6),(49,-1,3)]:
        delta=eps
        a=-2*e*delta*(h+eps*k)
        b=(e*delta)**2*(h+17*k)*(17*h+k)
        a,b=tidy(a,b)
        print("Q(sqrt(17)) model A=a*D, B=b:",eps,(h,k,e),(a,b),
              "dual discriminant",17*a*a-4*b,flush=True)
```
