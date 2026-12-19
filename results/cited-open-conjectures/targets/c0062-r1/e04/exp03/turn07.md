```python
from collections import defaultdict
from functools import reduce
from itertools import permutations
from math import gcd
from fractions import Fraction
import sympy as sp

z = sp.symbols("z")

def mult(f, g):
    h = defaultdict(int)
    for (a,b,i), c in f.items():
        for (u,v,j), e in g.items():
            h[a+u,b+v,i+j] += c*e
    return {k:c for k,c in h.items() if c}

def ct(f):
    return {k:c for k,c in f.items() if k[:2] == (0,0)}

roots = list(permutations((1,0,-1)))
H = {(0,0,0):1}
L = {(a,b,0):1 for a,b,_ in roots}
for a,b,_ in roots:
    for j in (0,1):
        H = mult(H,{(0,0,0):1,(a,b,j):-1})
HL = mult(H,L)
K = defaultdict(int,mult(ct(H),HL))
for k,v in mult(ct(HL),H).items():
    K[k] -= v
K = {k:v for k,v in K.items() if v}
D = sum(c*z**d for (_,_,d),c in ct(mult(K,L)).items())
orbs = defaultdict(lambda: [0]*13)
for (a,b,d),c in K.items():
    orbs[tuple(sorted((-a,-b,a+b),reverse=True))][d] += c
orbs = {k:c for k,c in orbs.items() if any(c)}
content = reduce(gcd,(abs(c) for ker in orbs.values() for c in ker))
print("orbit kernel content, Gram determinant:",content,sp.factor(D),flush=True)

# For s>=9 the column-3 hooks include [1],...,[8]. Check what
# remains after absorbing the Gram denominator using four of those hooks.
qint = lambda n: sum(z**i for i in range(n))
hook_rest = sp.cancel(36*sp.prod(qint(i) for i in (3,4,7,8))/D)
print("remaining polynomial from the four hooks:",sp.factor(hook_rest),flush=True)
assert all(x>=0 for x in sp.Poly(hook_rest,z).all_coeffs())

# Check the finite identities for the uniform high-edge expansion.
# Pochhammer factors of grade one have offsets 1-w-p,1-p,1+u-p,1+v-p
# in the numerator and 0,1,1,3,6 in the denominator. The other
# denominator is of grade two and starts at offset 1-w-2p.
theta = lin = quad = 0
hs = [0,1,1,3,6]
b = [z**j for j in hs]
B1 = sum(b)
B2 = sum(t*t for t in b)+(1+z)*sum(t*q for i,t in enumerate(b) for q in b[:i])
small_p_bound = None
for (w,u,v),ker in orbs.items():
    Q = (w*w+u*u+v*v)//2
    M = max(w,-v)
    val = next(i for i,c in enumerate(ker) if c)
    assert w>=1 and M<=5 and ker==ker[::-1]
    T = sum(c*z**(Q+d) for d,c in enumerate(ker))
    a = [z**(1+i) for i in (-w,0,u,v)]
    A1 = sum(a)
    A2 = z*sum(t*t for t in a)+(1+z)*sum(t*q for i,t in enumerate(a) for q in a[:i])
    # z^(-p) and z^(-2p) Durfee moments, relative to the zeroth.
    m1 = 1+z**w
    m2 = m1+z**(w-1)*(1+z**(w+1))
    theta += T
    lin += T*(B1-A1*m1)
    quad += T*(B2-(1+z)*B1*A1*m1+(A2+(1-z**2)*z**(1-w))*m2)

    for p in range(8):
        s0 = max(12,p+M)
        l = sorted([1+i-p+j for i in (-w,0,u,v) for j in range(3)]+hs*3)
        q = 1-w-2*p
        # Three linear factors, quadratic+linear, cubic, or two quadratics.
        offset = val+Q+p*(p+w)+min(sum(l[:3]),q+l[0],1,s0+2*q)
        small_p_bound = offset if small_p_bound is None else min(small_p_bound,offset)

poch = lambda n: sp.prod(1-z**i for i in range(1,n+1))
assert sp.expand(theta*(1-z**4)*(1-z)**2-z*D*poch(6)*poch(3))==0
assert sp.Poly(theta,z).nth(1)==36 and sp.Poly(theta,z).nth(0)==0
assert small_p_bound>=0
# For p>=8, valid discarded grades >=3 and excluded grades <=2
# both have valuation minus 3s >= Q+3-3M+p(p+w-3).
assert 3-3*5+8*(8+1-3)>0
assert sp.cancel(lin/((1-z)*theta)) == sp.cancel(-(1+z**3+z**6)/(1-z))
U = sp.Poly(sp.cancel(quad/theta),z)
prefix = [sum(U.nth(i) for i in range(j+1)) for j in range(U.degree()+1)]
assert min(prefix)>0
print("min remainder order minus 3s before dividing by theta:",small_p_bound,
      "; partial sums of numerator U of C2=U/((1-z)(1-z^2)):",prefix,flush=True)

# Uniform sign certificate through offset 3s-2, s>=12:
# put B_j=[z^j](1-z)^(-2s) and Hbig=prod_{i=s+1}^{3s}[i].
# B_j-2s*B_{j-s-1} <= [z^j]Hbig <= B_j (union bound on capped digits).
# Sum_{d<=j-s} B_d = ((2s+j-s)/(2s))*B_{j-s} <= 2 B_{j-s}.
# Thus Hbig*(1+z^s*C1) has coefficient >= B_j-(2s+6)*B_{j-s}.
# B_{j-s}/B_j <= (3s/(5s-1))^s <= (5/8)^s for j<=3s, s>=5.
# The resulting relative loss bound is decreasing for s>=12.
loss = (2*12+6)*Fraction(5,8)**12
assert loss<1 and Fraction(2*12+8,2*12+6)*Fraction(5,8)<1
print("uniform relative loss bound for the signed linear correction:",loss,
      "; quadratic correction coefficientwise nonnegative",flush=True)

def fac_prefix(n,cap):
    a = [1]+[0]*cap
    for i in range(1,n+1):
        run = 0
        nxt = []
        for j,c in enumerate(a):
            run += c-(a[j-i] if j>=i else 0)
            nxt.append(run)
        a = nxt
    return a

for s in (12,48):
    f = fac_prefix(3*s,2*s)
    E = (5*s*s+9*s-8)//2
    at_s = f[s]-1
    at_2s = f[2*s]-sum(sum(f[:s-j+1]) for j in (0,3,6))+3
    print("actual normalized coefficients (s; degree, value):",s,
          (E-s,at_s),(E-2*s,at_2s),flush=True)
```
