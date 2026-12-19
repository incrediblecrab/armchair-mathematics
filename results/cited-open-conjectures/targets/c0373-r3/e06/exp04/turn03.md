```python
from math import comb, factorial, gcd
from fractions import Fraction
from decimal import Decimal, getcontext, MAX_PREC, MAX_EMAX
from functools import lru_cache
import sys

E, R = 40, 6
sys.set_int_max_str_digits(0)
getcontext().prec = MAX_PREC
getcontext().Emax = MAX_EMAX
try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

def mul(a, b):
    if fmpz_poly is not None:
        p = fmpz_poly(a)
        return [int(c) for c in (p*(p if a is b else fmpz_poly(b))).coeffs()]
    if min(len(a),len(b)) < 18:
        q = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                q[i+j] += x*y
        return q
    assert min(a)>=0 and min(b)>=0
    bits = max(a).bit_length()+max(b).bit_length()+min(len(a),len(b)).bit_length()
    w = 1+bits*30103//100000
    def pack(v):
        return Decimal(''.join(str(c).zfill(w) for c in reversed(v)))
    x = pack(a)
    y = x if a is b else pack(b)
    s = str(x*y).zfill(w*(len(a)+len(b)-1))
    return [int(s[i:i+w]) for i in range(len(s)-w,-1,-w)]

@lru_cache(None)
def power(m,h):
    return [comb(m,i)*h**(m-i) for i in range(m+1)]

def shift(p,h):
    if len(p)<64:
        q = p.copy()
        for i in range(len(q)-2,-1,-1):
            for j in range(i,len(q)-1):
                q[j] += h*q[j+1]
        return q
    m = 1 << ((len(p)-1).bit_length()-1)
    lo = shift(p[:m],h)
    hi = mul(power(m,h),shift(p[m:],h))
    for i,c in enumerate(lo):
        hi[i] += c
    return hi

def linear(p,a,b):
    return [a*p[0]]+[a*p[i]+b*p[i-1] for i in range(1,len(p))]+[b*p[-1]]

def base(e):
    # e! P_{n,n-e} at n=2e+x.
    ans = [0]*(2*e+1)
    sq = [1]
    for t in range(e+1):
        p = sq
        for j in range(e-t):
            p = linear(p,4*e-2*t-1-j,2)
        c = (-1)**(e-t)*comb(e,t)
        for i,v in enumerate(p):
            ans[i] += c*v
        sq = linear(linear(sq,2*e-t,1),2*e-t,1)
    assert ans[-1]==1 and min(ans)>0
    return ans

# Independent polynomial identity check, not just numerical agreement at one n.
# Jacobi-Trudi expanded along the first row gives the binomial-basis
# coefficients (-1)^(e-p) f^{mu/(1^(e-p))} of f^{(n-e,mu)}.
# For their Gram matrix use DU-UD=I in the Young lattice: the inner
# product of the two remaining column shapes is 1 iff p+q-t <= e.
# Encode both integer polynomials in a carry-free radix after shifting.
def check_gram(e,p):
    bound = factorial(e)*factorial(2*e+1)
    B = 1 << (max(bound,max(p)).bit_length()+1)
    n = 2*e+B
    gram_counts = [(-1)**i*comb(n,i) for i in range(e+1)]
    a = 0
    for i in range(e+1):
        for j in range(i+1):
            g = sum(comb(i,t)*comb(j,t)*factorial(t)
                    for t in range(max(0,i+j-e),j+1))
            a += (1 if i==j else 2)*gram_counts[i]*gram_counts[j]*g
    v = 0
    for c in reversed(p):
        v = v*B+c
    # The true e!-scaled Taylor coefficients are nonnegative by the
    # hook product and bounded by e! P_{2e+1,e+1} <= bound. They are
    # integers by Vandermonde in the Gram sum (the finite shoulder sum).
    assert v == factorial(e)*a

row = [base(e) for e in range(E+1)]
for e,p in enumerate(row):
    check_gram(e,p)
scale = [Fraction(1,factorial(e)) for e in range(E+1)]
print("Gram checks through defect", E, flush=True)

for r in range(1,R+1):
    nxt, ns = [], []
    sharp_misses, nonstrict, stop = [], [], []
    num = checked = 0
    for d in range(len(row)-1):
        mid = shift(row[d],2)
        A = mul(mid,mid)
        if not d:
            nxt.append([1])
            ns.append(Fraction(1))
            stop.append(0)
            num += 1
            continue
        B = mul(shift(row[d-1],4),row[d+1])
        assert len(A)==len(B)==2**(r+1)*d+1 and min(B)>0
        # The exact infimum at infinity is determined by the two leading
        # coefficients. Does that same lower bound hold for EVERY finite n?
        limit = Fraction(A[-1],B[-1])
        u,v = limit.numerator,limit.denominator
        signs = [(v*a>u*b)-(v*a<u*b) for a,b in zip(A[:-1],B[:-1])]
        checked += len(signs)
        if min(signs)<0:
            sharp_misses.append((d,signs.index(-1),signs.count(-1)))
        elif min(signs)==0:
            nonstrict.append((d,signs.count(0)))
        weight = scale[d-1]*scale[d+1]/scale[d]**2
        rhoinf = limit/weight
        m,h = rhoinf.numerator,rhoinf.denominator
        if min(signs)>=0 and 2*m>=3*h and (2*m-3*h)**2>=5*h*h:
            stop.append(d)
        if d in (2**(r-1)-1,2**(r-1),2**(r-1)+1) and r>=5:
            print("limiting ratio floor(10^9*rho), depth",r-1,
                  "d",d,10**9*m//h,flush=True)
        q = [weight.denominator*a-weight.numerator*b for a,b in zip(A,B)]
        if min(q)<=0:
            print("Taylor positivity unresolved at",d,r,
                  "negative at threshold:",q[0]<0,flush=True)
            raise SystemExit
        g = gcd(*q)
        nxt.append([a//g for a in q])
        ns.append(scale[d]**2*g/weight.denominator)
        num += len(q)
    print("depth",r,"max d",len(nxt)-1,"positive coefficients",num,
          "sharp-bound comparisons",checked,"sharp misses",sharp_misses,
          "nonstrict below leading",nonstrict,
          "local golden-ratio certificate at depth",r-1,stop,flush=True)
    row,scale = nxt,ns
```
