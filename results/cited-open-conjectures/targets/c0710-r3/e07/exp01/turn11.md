```python
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from sympy import sqrt_mod

# Decide whether the four remaining ambiguous 13-sets were already
# excluded by (0,23,24,47), rather than by their reciprocal six-seed.
R = (0,-529,-576)
D, Dp = (2,1,2), (3,1,3)
# For D the covering equations are v²=2u²+529T², 2w²=v²+47T².
# In the conics omitting u and w, respectively, use the rational
# points (v,w,T)=(9,8,1) and (u,v,T)=(0,23,1).
assert 9**2+47 == 2*8**2 and 23**2 == 529
# The corresponding tangents, up to rational constants, are
# L0=9v-16w+47T and L2=v-23T. Dp[1]=1, so the Cassels pairing
# is the product over places of (L0*L2,3).
def leg_unit(n,p):
    return int(pow(n%p,(p-1)//2,p)==p-1)
def valunit(n,p):
    assert n
    v=0
    while n%p==0: v+=1; n//=p
    return v,n
def hilbert(a,b,p):
    v,x=valunit(a,p); w,y=valunit(b,p)
    if p==2:
        e=((x-1)//2)*((y-1)//2)+v*((y*y-1)//8)+w*((x*x-1)//8)
    else:
        e=v*w*((p-1)//2)+w*leg_unit(x,p)+v*leg_unit(y,p)
    return (-1)**(e%2)

symbols=[]
for p,u,k in [(2,2,12),(3,8,8)]:
    m=p**k
    vv=2*u*u+529
    ww=u*u+288
    # Request a root which lifts, not merely a root at this precision:
    # obtain unit roots at higher precision after removing even valuations.
    def roots(n):
        a,b=valunit(n,p)
        assert a%2==0 and (b%8==1 if p==2 else not leg_unit(b,p))
        return sorted({(int(z)*p**(a//2))%m for z in sqrt_mod(b,m*8 if p==2 else m,all_roots=True)})
    found=set()
    for v,w in product(roots(vv),roots(ww)):
        assert (v*v-vv)%m==0 and (w*w-ww)%m==0
        L0,L2=9*v-16*w+47,v-23
        if not L0*L2: continue
        if max(valunit(n,p)[0] for n in (L0,L2))+(3 if p==2 else 1)>k: continue
        symbol=hilbert(L0*L2,3,p)
        found.add(symbol)
        if len(found)==1 and (p,v,w)==(p,roots(vv)[0],roots(ww)[0]):
            print("local certificate p,modulus,u,v,w,L0,L2,symbol:",p,m,u,v,w,L0,L2,symbol)
    assert len(found)==1
    symbols.append(found.pop())

# At odd primes other than 3,23,47, take primitive local projective
# coordinates. The identities below give even valuations if a tangent
# vanishes mod p: it cannot vanish together with its companion tangent.
# For the first identity a common zero forces w=0,v=9T,128T=0;
# for the second it forces v=T=0, hence all coordinates zero.
from sympy import symbols as syms, expand
v,w,T=syms("v w T")
assert expand((9*v+47*T)**2-256*w*w+47*(v-9*T)**2)==128*(v*v+47*T*T-2*w*w).expand()
assert expand((v-23*T)*(v+23*T))==v*v-529*T*T
assert all(pow(3,(p-1)//2,p)==1 for p in (23,47))
assert prod(symbols)==-1
print("Pairing on the two non-torsion Selmer generators:",symbols,"product",prod(symbols))
print("Since Sel_2 / torsion has dimension 2 (turn 10), its alternating pairing is nondegenerate: rank 0.")

P=(F(552),F(25944))
def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z and y==-w: return None
    slope=((3*x*x-2*sum(R)*x+sum(R[i]*R[j] for i,j in [(0,1),(1,2),(0,2)]))/(2*y)
           if x==z else (w-y)/(z-x))
    u=slope*slope+sum(R)-x-z
    return u,slope*(x-u)-y
two=[None]+[(F(r),F(0)) for r in R]
tor=set(two+[add(P,Q) for Q in two])
assert len(tor)==8 and add(P,P) in two
bound=0; reductions=[]
for p in (5,7,11,13,17,19,29,31,37,41,43,53):
    qr={i*i%p for i in range(1,p)}
    n=1
    for x in range(p):
        a=prod(x-r for r in R)%p
        n+=1 if a==0 else 2 if a in qr else 0
    g=gcd(bound,n)
    if g!=bound: reductions.append((p,n))
    bound=g
    if bound==8: break
assert bound==8
s=(0,23,24,47)
ts={F(0)}|{F(25944,552-Q[0]) for Q in tor if Q and Q[0]!=552}
good=[]
for t in sorted(ts):
    a=[t.denominator*i-t.numerator for i in s]
    c=next(x for x in a if x)
    if all(c*x>=0 and isqrt(c*x)**2==c*x for x in a): good.append(t)
assert not good
print("Four-seed torsion bound reductions:",reductions,"finite slopes:",sorted(map(str,ts)),"admissible:",good)
print("After removing its four ambiguous placements from 60: distinct 13-sets = 56, oriented counts = 25,25,3,3.")
```
