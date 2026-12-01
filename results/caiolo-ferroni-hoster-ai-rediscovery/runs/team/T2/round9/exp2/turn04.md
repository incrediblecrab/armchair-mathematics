```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial
from time import monotonic

# Stress the two extremal graphs identified by the complete slices:
# sparse K_{2,n-2} and dense K_n minus two disjoint edges.
LIMIT = 160
start = monotonic()
W = (factorial(LIMIT)*factorial(LIMIT-1)).bit_length()
MASK = (1 << W)-1

@cache
def S(n,k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if not n else k*S(n-1,k)+S(n-1,k-1)

@cache
def L(n,h,k):
    if k < 0 or k > n:
        return 0
    return int(k == 0) if not n else (h+k)*L(n-1,h,k)+L(n-1,h,k-1)

@cache
def blocks(a,b,c):
    out = Counter()
    for h in range(c+1):
        for j in range(min(a,b)+1):
            v = S(c,h)*L(a,h,j)*L(b,h,j)*factorial(j)
            if v:
                out[h+j] += v
    return tuple(out.items())

@cache
def canon(a,b,c):
    if a == 1:
        a,c = 0,c+1
    if b == 1:
        b,c = 0,c+1
    return min(a,b),max(a,b),c

@cache
def H(a,b,c):
    n = a+b+c
    if n == 1:
        return 1
    rows = [0]*n
    for i in range(a+1):
        for j in range(b+1):
            v = comb(a,i)*comb(b,j)
            for k,t in blocks(a-i,b-j,c):
                q = i+j+k
                if q < n:
                    rows[q] += v*t*H(*canon(i,j,k))
    assert rows[1] == 1
    y = (-1)**(n-1)*(MASK << (W*(n-1)))
    for q in range(1,n):
        if rows[q]:
            d = n-q
            y -= (-1)**d*((rows[q] << (W*(d+1)))-rows[q])
    value,rem = divmod(y,MASK)
    assert rem == 0 and value > 0 and value.bit_length() <= W*(n-1)
    return value

def coefficients(key):
    a,b,c = key
    n = a+b+c
    packed = H(*key)
    f = tuple((packed >> (W*j)) & MASK for j in range(n-1))
    # For missing disjoint edges in K_n, each missing pair may be
    # monochromatic. For K_{2,b}, split by equality of the first two colors.
    if c == 0:
        assert f[0] == 2**b-1
    if b == 2:
        assert f[0] == factorial(n-1)-2*factorial(n-2)+factorial(n-3)
    assert f == f[::-1]
    p = n-2
    g = []
    for j in range(p//2+1):
        g.append(f[j]-sum(g[k]*comb(p-2*k,j-k) for k in range(j)))
    assert min(g) > 0
    return f,tuple(g)

def sign(g,u,s):
    value = g[-1]
    for j in range(len(g)-2,-1,-1):
        value = (g[j] << (s*(len(g)-1-j)))-u*value
    return (value > 0)-(value < 0)

def intervals(g,n):
    m = len(g)-1
    for bits in (3,4,5,6,7):
        found = []
        prev,sgn = (0,0),1
        for e in range(-n-8,20):
            s = max(0,bits-e)
            for k in range(1 << bits,2 << bits):
                u = k << max(0,e-bits)
                v = sign(g,u,s)
                if v and v != sgn:
                    found.append((Fraction(prev[0],1 << prev[1]),Fraction(u,1 << s)))
                    if len(found) == m:
                        return found
                if v:
                    prev,sgn = (u,s),v
    return None

def refine(g,br,j):
    lo,hi = br[j]
    if lo != hi:
        t = (lo+hi)/2
        v = sign(g,t.numerator,t.denominator.bit_length()-1)
        br[j] = ((t,t) if not v else
                 (t,hi) if v == (-1)**j else (lo,t))

def order(g,br,j,h,cs,k):
    for _ in range(100):
        if br[j][1] < cs[k][0]:
            return -1
        if cs[k][1] < br[j][0]:
            return 1
        refine(g,br,j)
        refine(h,cs,k)
    return 0

def run():
    tested = 0
    first_cross = first_unresolved = first_reversal = None
    separate = []
    for n in range(4,LIMIT+1):
        keys = [(2,n-2,0),(2,2,n-4)]
        pair = []
        for key in dict.fromkeys(keys):
            f,g = coefficients(key)
            br = intervals(g,n)
            if br is None:
                import sympy as sp
                z = sp.Symbol("z")
                p = sp.Poly.from_list(list(reversed(g)),z,domain=sp.ZZ).sqf_part()
                roots = p.count_roots(-sp.oo,0)
                print("grid unresolved:",key,"square-free degree",p.degree(),
                      "exact negative count",roots,flush=True)
                if roots < p.degree():
                    print("DEFICIT H ascending",f,"gamma ascending",g,flush=True)
                return
            tested += 1
            pair.append((g,br))
        if n == 4:
            separate.append(n)
            continue
        (g,br),(h,cs) = pair
        m = len(g)-1
        full = True
        crossed = 0
        for j in range(m):
            v = order(g,br,j,h,cs,j)
            if v == 1 and first_reversal is None:
                first_reversal = n,j+1
            if v == 0 and first_unresolved is None:
                first_unresolved = n,"corresponding",j+1
            if j+1 < m:
                for names,p,b,q,c in (("dense/sparse",h,cs,g,br),
                                       ("sparse/dense",g,br,h,cs)):
                    v = order(p,b,j,q,c,j+1)
                    if v >= 0:
                        full = False
                        if v == 1:
                            crossed += 1
                            if first_cross is None:
                                t = (c[j+1][1]+b[j][0])/2
                                first_cross = n,names,j+1,str(t)
                                print("FIRST BAND CROSSING: N, pair, j (1-based), cut",
                                      first_cross,
                                      "with t_(j+1) of second < cut < t_j of first",
                                      flush=True)
                        elif first_unresolved is None:
                            first_unresolved = n,names,j+1
        if full:
            separate.append(n)
        if n in (40,50,60,70,80,96,112,128,144,160):
            print("N",n,"gamma degree",m,"both have full exact negative counts;",
                  "adjacent bands crossed",crossed,"elapsed",int(monotonic()-start),
                  flush=True)
        if monotonic()-start > 195:
            break
    print("last complete N",n,"distinct graphs tested",tested,
          "all gamma roots strictly negative and simple")
    print("N with strict common separation of the extremes:",separate)
    print("first band crossing",first_cross,"first comparison unresolved",first_unresolved,
          "first reversal of corresponding extremal roots",first_reversal,flush=True)

run()
```
