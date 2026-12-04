```python
from itertools import accumulate, permutations, combinations
from collections import Counter

def partitions(n, cap):
    if not n:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for t in partitions(n-a, a):
            yield (a,)+t

def content(lam):
    return sum(a*(a-1)//2-i*a for i,a in enumerate(lam))

parts = [(lam, tuple(accumulate(lam)), content(lam)) for lam in partitions(36,36)]
def spectral(mu):
    pref = tuple(accumulate(sorted(mu, reverse=True)))
    return [(v,lam) for lam,cs,v in parts
            if len(cs)<=len(pref) and all(x>=y for x,y in zip(cs,pref))]

# Can a 7-block and one extra individually fixed ordinary label be isolated?
# For k>=8 also test isolating a single label alongside a k-block with
# exactly one factor of length divisible by 7.
for k in range(7,14):
    m,r = divmod(33-k,6)
    mu = (k,)+(6,)*m+((r,) if r else ())+(2,1)
    spec = spectral(mu)
    print("k, shape, min, zero shapes:",k,mu,min(spec)[0],
          [lam for v,lam in spec if not v])

# Natural position marginal on eight labels: impose a balanced mod-7 color
# count on the remaining seven after fixing any one label and its position.
# The seven-entry insertion vector u for label 7 must be rainbow. Inserting
# label 8 with weights v gives for label 7 at position k the equation
# u[k] sum(v[k+1:]) + u[k-1] sum(v[:k]) = 0 (omit out-of-range terms).
# Endpoint equations force both 7-windows of v rainbow, hence v[0]=v[7].
# Determine every phase pattern of (u,v) exactly using integer histograms.
def rot(bits, a):
    return ((bits << a) | (bits >> (7-a))) & 127

def surviving():
    out=[]
    # Normalize first v exponent to 0; last exponent is the same. Normalize
    # first u exponent to 0 independently (this does not change the equations).
    for tail in permutations(range(1,7)):
        v=(0,)+tail+(0,)
        u=[0]
        for k in range(1,7):
            L=sum(1<<x for x in v[1:k+1])
            R=sum(1<<x for x in v[:k])
            opts=[x for x in range(7) if rot(L,x)==rot(R,u[-1])]
            assert len(opts)<=1
            if not opts: break
            u+=opts
        else:
            if len(set(u))==7:
                out.append((tuple(u),v))
    return out

sol=surviving()
print("all normalized surviving (row 7, row 8) positional phases:",sol)

# Independently verify by exact polynomial-vector arithmetic over Q(zeta_7)
# that the two insertion operators force every position marginal on the
# first six labels to be constant. An arbitrary vector of length 6 enters
# the first operator; the kernel of the 8-by-6 composite is what matters.
import sympy as sp
z=sp.symbols('z')
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
K=QQ.cyclotomic_field(7)
w=K.unit
def insert(v):
    a=[w**i for i in v]
    n=len(a)
    M=[[K.zero for j in range(n-1)] for k in range(n)]
    for k in range(n):
        if k: M[k][k-1]=sum(a[:k],K.zero)
        if k<n-1: M[k][k]=sum(a[k+1:],K.zero)
    return DomainMatrix(M,(n,n-1),K)
for u,v in sol:
    P=insert(v)*insert(u)
    J=DomainMatrix([[K.one] for j in range(6)],(6,1),K)
    print("steps, composite rank, constant vector killed:",
          (u[1],v[1]),P.rank(),(P*J).is_zero_matrix)
```
