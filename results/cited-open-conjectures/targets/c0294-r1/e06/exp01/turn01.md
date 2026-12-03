```python
from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations
from functools import lru_cache

def density(c):
    if c == 5:
        return F(3, 8)
    return (1-F(2*c, 2**(c-1))) * (1-F(c-1, 3*(c-3)))

# Independent finite audit of the cut charges. Work with 4S to avoid halves.
for c in (5, 6):
    edges = list(combinations(range(c), 2))
    full = (1 << c) - 1
    counts, minima = [0]*3, [None]*3
    for mask in range(1 << len(edges)):
        out = [0]*c
        for j, (u, v) in enumerate(edges):
            if mask >> j & 1:
                u, v = v, u
            out[u] |= 1 << v
        deg = [x.bit_count() for x in out]
        score = sum((2*d-c+1)**2 for d in deg)
        if 0 in deg or c-1 in deg:
            category = 1
            assert score >= c*(c-1)
        else:
            def reaches_all(reverse):
                seen = todo = 1
                while todo:
                    b = todo & -todo
                    todo ^= b
                    adj = out[b.bit_length()-1]
                    if reverse:
                        adj = full ^ (adj | b)
                    new = adj & ~seen
                    seen |= new
                    todo |= new
                return seen == full
            category = 0 if reaches_all(False) and reaches_all(True) else 2
            if category == 2:
                assert c >= 6 and score >= 3*c*(c-3)
        counts[category] += 1
        if minima[category] is None or score < minima[category]:
            minima[category] = score
    print("cut audit c, counts(strong,extreme,other cut), min 4S, density bound:",
          c, counts, minima, density(c))

# Exact comparison exp(x)>y: Taylor partial sum and geometric remainder.
def exp_gt(x, y):
    term = total = F(1)
    j = 0
    while total <= y:
        nxt = term*x/(j+1)
        if j+2 > x and total + nxt/(1-x/(j+2)) <= y:
            return False
        term = nxt
        total += term
        j += 1
    return True

def needed_min(c, k):
    return ((c+1)*k-2+3)//4

def exponent(c, k):
    m = (c-1)*k
    # Smallest failing deviation from m/2, not largest allowed deviation.
    return F((m-2*(needed_min(c,k)-1))**2, 2*m)

# For n>=249 the unrounded exponent is >=n/40, and n exp(-n/40)
# decreases there. Check the boundary with rational arithmetic.
print("coarse e^(n/40)>2n:", [(n, exp_gt(F(n,40), 2*n)) for n in (248,249)])
residual = [(c,k) for c in range(5,249) for k in range(1,249//c+1)
            if c*k < 249 and not exp_gt(exponent(c,k),2*c*k)]
for c0 in (5,6):
    bad = sorted((c*k,c,k,exponent(c,k)) for c,k in residual if c>=c0)
    print("largest rounded Hoeffding failures for c>=", c0, bad[-5:])
print("residual (c,k) count after known k=1:", sum(k>=2 for c,k in residual))

def bin_parameters(c,k,B=None):
    B = factorial(c-1) if B is None else B
    a = density(c)/B
    base = F(k-1,B)/a**k
    # Product_{j=1}^k(1-j/(ar)) >= 1-k(k+1)/(2ar).
    R = int(base + F(k*(k+1),2)/a) + 1
    return B,a,base,R

def bins_win(B,a,k,r):
    m = int(a*r)
    return B*r*comb(m,k) > (k-1)*comb(r,k)

for c,k,B0 in [(5,2,24),(5,3,4),(6,2,120),(6,3,120),(7,2,720)]:
    B,a,base,R = bin_parameters(c,k,B0)
    last = next(r for r in range(R-1,max(k,int(base))-1,-1)
                if not bins_win(B,a,k,r))
    print("bins (c,k,B), alpha, sufficient R, exact last failing r, next r:",
          (c,k,B),a,R,last,last+1)
eligible = [(c,k) for c,k in residual if k>=2]
print("largest sufficient R over rounded residual (R,c,k):",
      max((bin_parameters(c,k)[3],c,k) for c,k in eligible))

# Refine the smallest triples using the same Prop 2.5 test, but with
# the exact hypergeometric tail instead of Hoeffding.
@lru_cache(None)
def profiles(q,r,s,lo=0):
    if q == 0:
        return ((),) if s == 0 else ()
    return tuple((d,)+p for d in range(max(lo,s-(q-1)*r),min(r,s//q)+1)
                 for p in profiles(q-1,r,s-d,d))

@lru_cache(None)
def root_test(c,r,k):
    assert (c-1)*r % 2 == 0
    L = needed_min(c,k)
    factors = [[comb(d,h)*comb(r-d,k-h) for h in range(k+1)]
               for d in range(r+1)]
    worst, witness = -1, None
    for p in profiles(c-1,r,(c-1)*r//2):
        poly = [1]
        for d in p:
            prod = [0]*(len(poly)+k)
            for i,v in enumerate(poly):
                for h,b in enumerate(factors[d]):
                    prod[i+h] += v*b
            poly = prod
        tail = sum(poly[:L]) + sum(poly[-L:])
        if tail>worst:
            worst,witness = tail,p
    return F(c*k*worst,comb(r,k)**(c-1)),witness

for r in range(4,17,2):
    print("exact union bound (c,r,k)=", (6,r,2), root_test(6,r,2))

first = None
for order in range(1,81):
    for c in range(6,order+1):
        if order % c:
            continue
        r = order//c
        if (c-1)*r % 2:
            continue
        for k in range(2,r-1):
            bound,p = root_test(c,r,k)
            if bound>=1:
                first = order,(c,r,k),bound,p
                break
        if first:
            break
    if first:
        break
print("first triple by ambient order not excluded by exact root union bound:",first)
```
