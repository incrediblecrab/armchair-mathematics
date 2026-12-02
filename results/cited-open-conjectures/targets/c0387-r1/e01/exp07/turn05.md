```python
from math import comb
from fractions import Fraction
from time import monotonic
from decimal import Decimal, localcontext, MAX_EMAX, Inexact

try:
    from gmpy2 import mpz
except ImportError:
    mpz = None

# Write D=d+1, C=1+x+x^2, H=h*_Q as in turn 4. Gamma inversion
# after the third Veronese gives gamma_i=[x^(3i)] H(x) K(x), where
# K=(1-x^3) C^D/(1+x^3)^p, p=D+1-r-2i. All H_a are nonnegative.
#
# Uniform certificate: if i<=D/10, G=C^D/(1+x^3)^p has successive
# coefficient ratios at least 7/3 through j=3i. Log differentiation gives
# j G_j=(D+1-j)G_{j-1}+(2D+2-j)G_{j-2}-(3p+j-3)G_{j-3}
#       +(D-3p-j+4)G_{j-4}+(2D-3p-j+5)G_{j-5}.
# Since 3p+j <= 3D-j, the last three terms cost at most G_{j-2}
# times (3D-j)v+(2D-j)v^2+(D-j)v^3, v=3/7, by induction.
# This costs less than (2D-j)G_{j-2}; the first term suffices since
# D-j >= (7/3)j. Consequently K_j=G_j-G_{j-3}>0 and H_0=1 suffices.
v = Fraction(3,7)
for z in (0,Fraction(3,10)):  # affine inequalities in z=j/D
    assert (3-z)*v+(2-z)*v**2+(1-z)*v**3 < 2-z
    assert 1-z >= z/v

def triangle(w):
    q = len(w)-1
    if q <= 72:
        t = w[q//3]**3 if q%3 == 0 else 0
        for a in range((q+2)//3):
            p = q-a
            t += 3*w[a]*(w[a]*w[p-a]+(0 if p%2 else w[p//2]**2)
                         + 2*sum(w[b]*w[p-b] for b in range(a+1,(p+1)//2)))
        return t
    if mpz is not None:
        b = (2*max(w).bit_length()+len(w).bit_length()+7)//8
        u = mpz(int.from_bytes(b''.join(x.to_bytes(b,'little') for x in w),'little'))
        digits = memoryview(int(u*u).to_bytes((2*q+1)*b,'little'))
        return sum(x*int.from_bytes(digits[j*b:(j+1)*b],'little')
                   for j,x in enumerate(reversed(w)))
    b = 2*len(str(max(w)))+len(str(len(w)))
    z = ''.join(str(x).zfill(b) for x in reversed(w))
    with localcontext() as ctx:
        ctx.prec,ctx.Emax = 2*len(z),MAX_EMAX
        ctx.traps[Inexact] = True
        u = Decimal(z)
        digits = format(u*u,'f')[-b*len(w):]
    return sum(x*int(digits[j*b:(j+1)*b]) for j,x in enumerate(w))

def kernel(D,p,J):
    # K=(1-x^3)^(D+1)/( (1-x)^D (1+x^3)^p ).
    # Multiply its logarithmic derivative by 1-x^6.
    a = [0]*5+[1]
    for j in range(1,J+1):
        a.append((D*(a[-1]+a[-2]+a[-4]+a[-5])
                  -(2*D+3+3*p)*a[-3]+(j-9-2*D+3*p)*a[-6])//j)
    return a[5:]

cache = {}
deadline = monotonic()+265
def check(r,n,lo,hi,verify=False):
    D = 3+3*n*(3*r-2)
    s,u = D-r,D-3*r
    top = min(hi,s//2)
    A,B,L,H = cache.setdefault((r,n),([1],[1],[1],[1]))
    delta = [(-1)**j*comb(D,j) for j in range(min(3*top,u)+1)]
    def extend(q):
        while len(H)<=q:
            if monotonic()>deadline:
                raise TimeoutError
            a = len(H)
            A.append(comb(a+r-1,r-1)**n)
            B.append(comb(a+2*r-1,2*r-1)**n)
            L.append(triangle([A[j]*B[a-j] for j in range(a+1)]))
            H.append(sum(delta[j]*L[a-j] for j in range(a+1)))
            assert H[-1]>=0
    row = kernel(D,s+1-2*lo,3*top)
    answers = []
    minbound = None
    for i in range(lo,top+1):
        J = 3*i
        last = min(J,u)
        # After the last negative summand, any positive partial sum
        # certifies gamma_i>0 without needing further Ehrhart counts.
        first_bad = next((j for j in range(J-last,J+1) if row[j]<0),None)
        a = last if verify else (0 if first_bad is None else J-first_bad)
        extend(a)
        bound = sum(H[b]*row[J-b] for b in range(a+1))
        while bound<=0 and a<last:
            a += 1
            extend(a)
            bound += H[a]*row[J-a]
        if bound<=0:
            print("EXACT NONPOSITIVE r,n,i,gamma_i",r,n,i,bound,flush=True)
            raise SystemExit
        if verify:
            answers.append(bound)
        minbound = bound if minbound is None else min(minbound,bound)
        if i<top:
            row = [a+2*b+c for a,b,c in zip(row,[0]*3+row,[0]*6+row)]
    return answers,minbound

assert check(2,1,0,6,True)[0] == [
    1,41572,13364488,526019168,4537440881,9423406700,3490447488]
print("uniform cone certified: every r,n, 10*i<=d+1",flush=True)
prev = 64
for K in (128,160,192,224,256):
    # For D>=10*K the cone already covers these indices; the previous
    # exhaustive run covers D<=601. Only a finite annulus remains.
    pairs = sorted((D,r,n)
        for r in range(2,(10*K+3)//9+1)
        for n in range(1,(10*K-4)//(3*(3*r-2))+1)
        if 601 < (D:=3+3*n*(3*r-2)) < 10*K)
    tested = count = 0
    for D,r,n in pairs:
        lo = 1+max(prev,D//10)
        hi = min(K,(D-r)//2)
        if lo>hi:
            continue
        try:
            if monotonic()>deadline:
                raise TimeoutError
            check(r,n,lo,hi)
        except TimeoutError:
            print("stopped before completing D,r,n",D,r,n,
                  "in stage",K,"completed pairs/coefficients",tested,count,
                  "guaranteed universal prefix",max(prev,D//10),flush=True)
            raise SystemExit
        tested += 1
        count += hi-lo+1
    print("ALL parameters: positive through min(floor(s/2),",K,");",
          "new finite pairs/coefficients",tested,count,
          "largest q needed for H_q",max(len(c[3])-1 for c in cache.values()),flush=True)
    prev = K
```
