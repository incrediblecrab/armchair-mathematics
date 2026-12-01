```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial
from time import monotonic

# Test actual intermediate graphs at the first failure of common separation.
N = 75
W = (factorial(N)*factorial(N-1)).bit_length()
MASK = (1 << W)-1
start = monotonic()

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
        v = S(c,h)
        if v:
            for j in range(min(a,b)+1):
                w = v*L(a,h,j)*L(b,h,j)*factorial(j)
                if w:
                    out[h+j] += w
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
                    rows[q] += (v*t)*H(*canon(i,j,k))
    y = (-1)**(n-1)*(MASK << (W*(n-1)))
    for q in range(1,n):
        d = n-q
        y -= (-1)**d*((rows[q] << (W*(d+1)))-rows[q])
    value,rem = divmod(y,MASK)
    assert rows[1] == 1 and not rem and 0 < value < 1 << (W*(n-1))
    return value

def coefficients(key):
    a,b,c = key
    n = a+b+c
    value = H(*key)
    p = n-2
    f = tuple((value >> (W*j)) & MASK for j in range(p+1))
    linear = sum(S(a,j)*(-1)**(c+j-1)*factorial(c+j-1)*(-c-j)**b
                 for j in range(a+1) if c+j)
    assert f == f[::-1] and f[0] == abs(linear)
    g = []
    for j in range(p//2+1):
        g.append(f[j]-sum(g[k]*comb(p-2*k,j-k) for k in range(j)))
    assert min(g) > 0
    return f,tuple(g)

def direct_gamma(a,b,c):
    # Independent Theorem 4.9 calculation on the actual bond lattice.
    # Label a cover by the first edge joining the two merged components.
    n = a+b+c
    edges = [(1<<i,1<<j) for i in range(n) for j in range(i+1,n)
             if not (j < a or a <= i < j < a+b)]
    @cache
    def covers(part):
        out = []
        for i,u in enumerate(part):
            for j in range(i):
                v = part[j]
                label = next((e for e,(l,r) in enumerate(edges)
                              if (u&l and v&r) or (u&r and v&l)),None)
                if label is not None:
                    rest = [t for k,t in enumerate(part) if k not in (i,j)]
                    out.append((label,tuple(sorted(rest+[u|v]))))
        return out
    @cache
    def walk(part,prev,asc):
        if len(part) == 1:
            return (int(not asc),)
        out = [0]*((n-2)//2+2)
        for label,target in covers(part):
            new = int(prev >= 0 and prev < label)
            if asc and new:
                continue
            for j,v in enumerate(walk(target,label,new)):
                if v:
                    out[j+new] += v
        while len(out)>1 and not out[-1]:
            out.pop()
        return tuple(out)
    g = walk(tuple(1<<j for j in range(n)),-1,0)
    covers.cache_clear()
    walk.cache_clear()
    return g

small = 0
for n in range(4,9):
    for a in range(2,n//2+1):
        for b in range(a,n-a+1):
            key = a,b,n-a-b
            f,g = coefficients(key)
            assert direct_gamma(*key) == g
            small += 1
            if key == (4,4,0):
                print("independent saturated-chain check",key,"H ascending",f,"gamma",g)
print("independent full-gamma matches",small,flush=True)

def sign(g,t):
    u,v = t.numerator,t.denominator
    y = g[-1]
    if v & (v-1):
        den = 1
        for h in reversed(g[:-1]):
            den *= v
            y = h*den-u*y
    else:
        s = v.bit_length()-1
        for j,h in enumerate(reversed(g[:-1]),1):
            y = (h << (s*j))-u*y
    return (y > 0)-(y < 0)

grid = [Fraction(k << max(0,e-3),1 << max(0,3-e))
        for e in range(-N-8,20) for k in range(8,16)]

def isolate(key,f,g):
    br = []
    prev,sgn = Fraction(0),1
    for t in grid:
        v = sign(g,t)
        if v:
            if v != sgn:
                br.append((prev,t))
                if len(br) == len(g)-1:
                    return br
            prev,sgn = t,v
    import sympy as sp
    z = sp.Symbol("z")
    p = sp.Poly.from_list([(-1)**j*g[j] for j in range(len(g)-1,-1,-1)],
                          z,domain=sp.ZZ)
    iv = p.intervals(eps=sp.Rational(1,2**100))
    positive = [(Fraction(lo),Fraction(hi),mult) for (lo,hi),mult in iv
                if lo >= 0 and hi > 0]
    sf = p.sqf_part().degree()
    if len(positive) != sf:
        print("DEFICIT",key,"H ascending",f,"gamma ascending",g,
              "sqf degree",sf,"negative gamma count",len(positive),flush=True)
        raise SystemExit
    if sf != p.degree():
        print("all negative, repeated roots",key,"multiplicities",positive,flush=True)
        raise SystemExit
    return [(lo,hi) for lo,hi,_ in positive]

def refine(g,br,j):
    lo,hi = br[j]
    if lo < hi:
        t = (lo+hi)/2
        v = sign(g,t)
        br[j] = (t,t) if not v else ((t,hi) if v == (-1)**j else (lo,t))

def less(g,br,j,h,cs,k):
    for _ in range(100):
        if br[j][1] < cs[k][0]:
            return 1
        if cs[k][1] < br[j][0]:
            return -1
        refine(g,br,j)
        refine(h,cs,k)
    return 0

def run():
    data = {}
    counts = Counter()
    exceptions = {}
    cut = Fraction(4947,1048576)
    tags = {}
    complete = []
    for a in range(2,N//2+1):
        for b in range(a,N-a+1):
            if monotonic()-start > 210:
                print("last complete small sides",complete,
                      "last tested",next(reversed(data)),flush=True)
                break
            c = N-a-b
            key = a,b,c
            f,g = coefficients(key)
            br = isolate(key,f,g)
            data[key] = g,br
            m = len(g)-1
            v = sign(g,cut)
            below = sum(hi <= cut or (lo < cut < hi and v == (-1)**(j+1))
                        for j,(lo,hi) in enumerate(br))
            tags[key] = (below,v == 0)
            pairs = []
            if b > a:
                pairs.append(("larger side to clique",key,(a,b-1,c+1)))
            if a > 2:
                pairs.append(("smaller side to clique",key,(a-1,b,c+1)))
                pairs.append(("balance",(a-1,b+1,c),key))
            for kind,left,right in pairs:
                g1,r1 = data[left]
                g2,r2 = data[right]
                moved = [less(g1,r1,j,g2,r2,j) for j in range(m)]
                gap = [less(g2,r2,j,g1,r1,j+1) for j in range(m-1)]
                status = ("unresolved" if 0 in moved+gap else
                          "reversal" if -1 in moved else
                          "not interlaced" if -1 in gap else "strict right interlacing")
                counts[kind,status] += 1
                if status != "strict right interlacing":
                    exceptions.setdefault((kind,status),(left,right,moved,gap))
        else:
            complete.append(a)
            if a in (2,3,4,6,8,12,16,24,32,N//2):
                print("N=75 completed small side",a,"cumulative graphs",len(data),
                      "elapsed sec",int(monotonic()-start),flush=True)
            continue
        break
    print("N=75 exact count",len(data),"all", (N-2)//2,
          "gamma zeros distinct and negative per graph;",
          "completed small sides",complete)
    print("adjacent graph comparisons",sorted(counts.items()),"exceptions",exceptions)
    ranges = []
    for b in range(2,N-1):
        key = 2,b,N-2-b
        if key not in tags:
            break
        tag = tags[key]
        if ranges and ranges[-1][2] == tag:
            ranges[-1][1] = b
        else:
            ranges.append([b,b,tag])
    print("a=2 path, [first b,last b,(# t-roots below 4947/1048576,cut is root)]",
          ranges,flush=True)

run()
```
