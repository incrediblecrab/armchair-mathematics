```python
import itertools
import math
from collections import Counter
import sympy as s

# Test whether any untested parameter can have a trace factor of degree <= 6.
# Every root z of S satisfies 1/2 < |z| < 2: S is reciprocal, its leading
# coefficient is 2, and all coefficients have magnitude <= 2. Consequently
# every trace root has magnitude < 5/2.
t = s.Symbol("t")
def poly(a):
    return s.Poly.from_list(list(reversed(a)), t, domain=s.QQ)

one, X = poly([1]), poly([0, 1])
def lucas_mod(k, C):
    L = [2*one, X.rem(C)]
    for j in range(2, k+1):
        L.append((X*L[-1] - L[-2]).rem(C))
    return L

def real_cyclo(k):
    f = s.cyclotomic_poly(k, t, polys=True)
    d = f.degree()//2
    a, b = 2*one, X
    h = int(f.nth(d))*one
    for j in range(1, d+1):
        h += int(f.nth(d+j))*b
        a, b = b, X*b-a
    return h

# At tau=2*cos(2*pi/k), H | T implies Norm(H(tau)) | Norm(T(tau)).
# The latter depends only on q modulo k when k is neither 3 nor 10.
screens = []
for k in (8, 12, 5, 7, 9, 14, 18, 15, 16, 20, 24, 21, 28, 30, 36, 11, 13, 17, 19, 23):
    C = real_cyclo(k)
    L = lucas_mod(2*k, C)
    u, v = (X+one).invert(C), (X*X-X-one).invert(C)
    norms = {}
    for r in range(1, k):
        if (r-1) % math.gcd(6,k) or math.gcd(r*(2*r-1),k) != 1:
            continue
        h = ((L[2*r-1]+one)*u + (L[r]**2-L[r]-one)*v).rem(C)
        n = abs(C.resultant(h))
        assert n and n.q == 1
        norms[r] = int(n)
    if C.degree() == 2:
        a, b = int(C.nth(1)), int(C.nth(0))
        U, V = [1], [0]
        for j in range(6):
            U.append(-b*V[-1])
            V.append(U[-2]-a*V[-1])
        def norm(h, a=a, b=b, U=U, V=V):
            u = sum(c*z for c,z in zip(h,U))
            v = sum(c*z for c,z in zip(h,V))
            return abs(u*u-a*u*v+b*v*v)
    else:
        def norm(h, C=C):
            return abs(int(C.resultant(poly(h))))
    screens.append((k, norm, norms, set(norms.values())))

# T(-2)=T(0)=T(1)=T(2)=2, whereas T(-1)=p+1=2q.
# First interpolate the remainder I of H modulo P=(t+2)t(t-1)(t-2).
nodes = (-2, 0, 1, 2)
P = poly([0, 4, -4, -1, 1])
basis = [P.exquo(X-z)*s.Rational(24,P.diff().eval(z)) for z in nodes]
remainders = []
for vals in itertools.product((-2,-1,1,2), repeat=4):
    I = sum((v*b for v,b in zip(vals,basis)), 0*one)
    coeff = [int(I.nth(i)) for i in range(4)]
    if not any(c % 24 for c in coeff):
        remainders.append(tuple(c//24 for c in coeff))
print("integer interpolation remainders",len(remainders),flush=True)

# For degree D<=6 only the top D-3 coefficients need enumeration.
# Vieta bounds |h[D-j]| <= LC*binom(D,j)*(5/2)^j.
def quotients(D):
    for A in (1,2):
        if D == 4:
            yield (A,)
            continue
        b1 = 5*D*A//2
        for high1 in range(-b1,b1+1):
            g1 = high1+A
            if D == 5:
                yield (g1,A)
                continue
            b2 = 25*math.comb(D,2)*A//4
            for high2 in range(-b2,b2+1):
                yield (high2+g1+4*A,g1,A)

hits = []
counts = Counter()
def check(h, forced):
    if math.gcd(*h) != 1:
        return
    counts["primitive after five evaluations"] += 1
    for k, norm, by_r, allnorms in screens:
        a = norm(h)
        if not a:
            return
        if forced:
            if by_r[forced % k] % a:
                return
        elif not any(n % a == 0 for n in allnorms):
            return
    hits.append((h,forced))

def parameter(v):
    v = abs(v)
    if v in (1,2):
        return 0  # arbitrary admissible q > 997
    q = v if v%2 else v//2
    return q if q > 997 and s.isprime(q) and s.isprime(2*q-1) else -1

for I in remainders:
    h = list(I)
    while h and not h[-1]:
        h.pop()
    if len(h)>1 and h[-1] in (1,2):
        q = parameter(sum(c*(-1)**j for j,c in enumerate(h)))
        if q >= 0:
            check(tuple(h),q)

for D in (4,5,6):
    for G in quotients(D):
        pg = [0]*(D+1)
        for i,c in enumerate(G):
            for j,a in enumerate((0,4,-4,-1,1)):
                pg[i+j] += c*a
        minus_one = -6*sum(c*(-1)**j for j,c in enumerate(G))
        for I in remainders:
            q = parameter(minus_one+I[0]-I[1]+I[2]-I[3])
            if q >= 0:
                check(tuple(v+c for v,c in zip(pg[:4],I))+tuple(pg[4:]),q)
    print("completed degree",D,"survivors so far",len(hits),flush=True)

print("counts",dict(counts))
print("surviving (ascending H coefficients, forced q or 0)",hits)
```
