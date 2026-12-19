```python
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt

def root5(n):
    x = 1 << ((n.bit_length()+4)//5)
    while True:
        y = (4*x+n//x**4)//5
        if y >= x:
            assert x**5 <= n < (x+1)**5
            return x
        x = y

def convergent(p,q,k):
    if q == 1:
        return (2*p-1)**5 < 32*k and k < (p+1)**5
    b = pow(p,-1,q)
    a = (p*b-1)//q
    return (p+a)**5 < k*(q+b)**5 and k*(2*q-b)**5 < (2*p-a)**5

# Certify maxima of the gains themselves, not just of R: the rankings
# need not agree. Every convergent satisfies |p-T^(1/5)| < 1/q.
# Exact log intervals: bracket n^(2^t) by m*2^s using directed integer
# rounding after each square, retaining 96 leading bits.
def logbounds(n,t):
    def endpoint(up):
        m,s = n,0
        for j in range(t+1):
            shift = max(0,m.bit_length()-96)
            m = (m+((1<<shift)-1 if up else 0))>>shift
            s += shift
            if j != t:
                m,s = m*m,2*s
        return s+m.bit_length()-1
    return endpoint(False),endpoint(True)+1

# Fast first pass: 512*log2(n) bracketed from its leading bits.
tab = [(j**512).bit_length()-1 for j in range(4096,8194)]
def coarse(n):
    shift = n.bit_length()-13
    j = n>>shift if shift>=0 else n<<-shift
    return 512*shift+tab[j-4096], 512*shift+tab[j+1-4096]+1

for ell in (109,151):
    A = [3**i for i in range(257)]
    B = [ell**i for i in range(257)]
    grid = [[a*b for b in B[:52]] for a in A[:52]]
    @lru_cache(None)
    def divisors(i,j):
        return sorted(x for row in grid[:i+1] for x in row[:j+1])

    count = 0
    frontline = [[],[]]
    lower = [Fraction(0),Fraction(0)]
    Rbest = [Fraction(0),Fraction(0)]
    for a in range(257):
        for b in range(257):
            if a%5==b%5==0:
                continue
            T = A[a]*B[b]
            r = root5(T)
            qs = divisors(a//5,b//5)
            for p in (r,r+1):
                if gcd(p,T)!=1:
                    continue
                V = p**5
                d = V-T
                # q*|d| < 5*(r+1)^4 follows by factoring V-T.
                i = bisect_right(qs,(5*(r+1)**4-1)//abs(d))
                while i:
                    i -= 1
                    q = qs[i]
                    if p*q==1:
                        break
                    k = T//q**5
                    if not convergent(p,q,k):
                        continue
                    count += 1
                    P = abs(d)*p*k*q
                    pl,ph = coarse(P)
                    for h,M in enumerate((min(T,V),max(T,V))):
                        Rbest[h] = max(Rbest[h],Fraction(M*M,P**3))
                        ml,mh = coarse(M)
                        if mh*lower[h].denominator >= pl*lower[h].numerator:
                            frontline[h].append((M,P,(a,b,p,q,k,d)))
                            lower[h] = max(lower[h],Fraction(ml,ph))
                    break  # both scores increase with q at fixed T,p

    print("ell",ell,"bracket roots admitting a convergent presentation",count,
          "independent exact R maxima",list(map(str,Rbest)),flush=True)
    for h in (0,1):
        cand = frontline[h]
        for t in (12,24,48,96):
            rec = []
            for M,P,obj in cand:
                ml,mh = logbounds(M,t)
                pl,ph = logbounds(P,t)
                rec.append((Fraction(ml,ph),Fraction(mh,pl),(M,P,obj)))
            L = max(lower[h],max(lo for lo,hi,x in rec))
            cand = [x for lo,hi,x in rec if hi>=L]
            if len(cand)==1:
                break
        assert len(cand)==1
        M,P,obj = cand[0]
        print("actual gain max, numerator",("min","max")[h],
              "= log(%s)/log(%s)"%(M,P),"at (a,b,p,q,k,d)",obj,flush=True)
    divisors.cache_clear()

# Audit the p-adic log truncation for all precisions used in turn 5.
# If a term of degree n has coefficients divisible by l^(n*(t+1)),
# division by n loses at most floor(log_l(n)) digits. This lower
# valuation bound is increasing with n, so it also controls the tail.
for l,h in ((3,4430),(109,1038),(151,970)):
    t = isqrt(h)+1
    n = 1
    target = h+t+1
    while n*(t+1)-(n.bit_length()+1)//2 < target:
        n += 1
    v = 0
    while l**(v+1)<=n:
        v += 1
    assert n*(t+1)-v >= target
    print("local",l,"first possible log-tail index",n,
          "certified tail valuation >=",n*(t+1)-v,"needed",target)
```
