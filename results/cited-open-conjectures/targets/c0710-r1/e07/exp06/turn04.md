```python
from fractions import Fraction as F
from math import gcd, isqrt, prod
from collections import Counter
import sympy as sp

# Saturate the rank-one quotient. Shift the Turn 2 coordinate by -32:
# E: y²=x(x+32)(x-3), P=(24,168), X=(x+144)/168.
P = (F(24), F(168))
T = [None] + [(F(x), F(0)) for x in (-32, 0, 3)]

def plus(U,V):
    if U is None: return V
    if V is None: return U
    x,y=U; z,w=V
    if x==z and y==-w: return None
    m=(3*x*x+58*x-96)/(2*y) if U==V else (w-y)/(z-x)
    h=m*m-29-x-z
    return h,m*(x-h)-y

# For x=A/B reduced, the duplication coordinates before cancellation are
# f=(A²+96B²)², g=4AB(A+32B)(A-3B). If p|B then p does not divide f.
x=sp.symbols('x')
f=(x*x+96)**2
g=4*x*(x+32)*(x-3)
res=abs(int(sp.resultant(f,g,x)))
def coords(a):
    return (a*a+96)**2, 4*a*(a+32)*(a-3)
def max_cancel(p):
    live=[0]; mod=1
    while live:
        prev=mod
        mod*=p
        live=[z for r in live for j in range(p) for z in [r+j*prev]
              if all(c%mod==0 for c in coords(z))]
    return prev
cp={int(p):max_cancel(int(p)) for p in sp.factorint(res)}
C=prod(cp.values())
print("resultant, maximal local cancellation factors, global bound:",res,cp,C)
assert C<225**3

# H=max(|A|,B). The uncancelled numerator is >=H⁴; both coordinates
# are <=97² H⁴. Telescoping on duplication gives, for
# h*(U)=lim log H(x(2^k U))/4^k (twice the canonical height):
# H/C^(1/3) <= exp(h*(U)) <= H*(97²)^(1/3).
# If P=mQ+T for |m|>=2, then h*(Q)=h*(P)/m² and necessarily H(x(Q))<1125.
assert 97**2<22**3 and 24*22<5**4
bound=1125
multiples=[None]
for n in range(1,21):
    multiples.append(plus(multiples[-1],P))
lookup={}
for n,A in enumerate(multiples):
    for j,t in enumerate(T):
        U=plus(A,t)
        if U is not None:
            code=(n,j)
            assert U[0] not in lookup or lookup[U[0]]==code
            lookup[U[0]]=code

# A reduced x on this integral monic cubic has square denominator.
small=[]
for b in range(1,isqrt(bound)+1):
    B=b*b
    for A in range(-bound,bound+1):
        if gcd(A,b)!=1: continue
        z=A*(A+32*B)*(A-3*B)
        if z>=0 and isqrt(z)**2==z:
            small.append(F(A,B))
missing=[str(v) for v in small if v not in lookup]
print("small rational abscissae, unmatched:",len(small),missing)
assert not missing
print("small abscissae by |n| in nP+T:",sorted(Counter(lookup[v][0] for v in small).items()))
print("generator certificate: every possible division point already belongs to <P,E[2]>")

# The separate-square tests fix the entire Kummer class: x+32, x, x-3
# must be 56,24,21 times rational squares. This is precisely P+2E(Q).
# Since the torsion order is 4, every such non-torsion point is nP, n odd.
for n in (1,3,5,7):
    h,y=multiples[n]
    X=(h+144)/168
    factors=(3*X-2,7*X-6,8*X-7)
    def sq(v):
        return v>=0 and all(isqrt(k)**2==k for k in (v.numerator,v.denominator))
    assert all(map(sq,factors))
    print("n, X, X square:",n,str(X),sq(X))
```
