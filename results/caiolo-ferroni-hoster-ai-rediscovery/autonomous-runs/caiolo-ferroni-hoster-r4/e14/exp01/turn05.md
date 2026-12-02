```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb
from time import monotonic
from sympy import Poly, symbols

# Independent defining inversion: compute the characteristic polynomial
# of each lower flat from its represented arrangement, not the upper
# recurrence. Also fill in ranks below 9 for arbitrary gain order.
start = monotonic()
R, Q = 9, 17
# By Theorem 4.9, H(1) <= 2^R times the number of maximal chains.
# An ordered column basis determines its chain, so each nonnegative
# coefficient of every H considered below is strictly less than X.
bits = 2 + R*(1+(R+Q*comb(R,2)).bit_length())
X = 1 << bits

def canon(parts):
    return tuple(sorted((a,b) for a,b in parts if a))

@cache
def rk(S):
    return sum(a for a,b in S)

@cache
def stir(n,k):
    if n==0:
        return int(k==0)
    if not 1<=k<=n:
        return 0
    return k*stir(n-1,k)+stir(n-1,k-1)

@cache
def classes(s):
    # Number of partitions into b orbit/color classes, none crossing parts.
    if not s:
        return (1,)
    old = classes(s[:-1])
    out = [0]*(sum(s)+1)
    for i,c in enumerate(old):
        for j in range(1,s[-1]+1):
            out[i+j] += c*stir(s[-1],j)
    return tuple(out)

@cache
def graphic_rev(s):
    # Connected graphic block: chromatic polynomial divided by lambda.
    n = sum(s)
    f = 1
    val = 0
    for b in range(1,n+1):
        val += classes(s)[b]*X**(n-b)*f
        f *= 1-b*X
    return val

@cache
def nonzero_rev(s,q):
    # At field size lambda=1 mod q the nonzero coordinates are colored
    # from (lambda-1)/q free q-orbits. Evaluate the reverse at X.
    n = sum(s)
    val,f = 0,1
    for b,c in enumerate(classes(s)):
        val += c*(q*X)**(n-b)*f
        f *= 1-(1+b*q)*X
    return val

@cache
def zero_rev(S,q):
    s = tuple(a for a,u in S)
    v = nonzero_rev(s,q)
    # A complement coloring can have zeros only on unmarked vertices
    # of ONE part. Restoring d deleted coordinates shifts the reverse.
    for i,(a,u) in enumerate(S):
        for d in range(1,a-u+1):
            t = tuple(sorted(k for k in s[:i]+(a-d,)+s[i+1:] if k))
            v += comb(a-u,d)*X**d*nonzero_rev(t,q)
    return v

@cache
def lower(Z,blocks,q):
    k = rk(Z)
    v = zero_rev(Z,q)
    for s in blocks:
        v *= graphic_rev(s)
        k += sum(s)-1
    assert k>0
    K,rem = divmod((-1)**k*v,X-1)
    assert rem==0
    return K

@cache
def flats(S):
    n = rk(S)
    V = (1<<n)-1
    pm = []
    pos = U = 0
    for a,u in S:
        pm.append(((1<<a)-1)<<pos)
        U |= ((1<<u)-1)<<pos
        pos += a
    masks = range(V+1)
    shapes = [tuple(sorted(v for p in pm if (v := (p&m).bit_count()))) for m in masks]
    mixed = [len(s)>=2 for s in shapes]

    @cache
    def partitions(m):
        # Partition exactly m into connected NONSINGLETON blocks.
        if not m:
            return (((),1),)
        i = m & -m
        t = rest = m^i
        D = Counter()
        while t:
            b = i|t
            if mixed[b]:
                for tail,c in partitions(m^b):
                    D[tuple(sorted(tail+(shapes[b],)))] += c
            t = (t-1)&rest
        return tuple(D.items())

    C = Counter()
    for z in masks:
        if not mixed[z] and z&~U:
            continue
        Z = canon(((z&p).bit_count(),(z&p&U).bit_count()) for p in pm)
        marks = U
        for p in pm:
            if z&~p:
                marks |= p
        rest = V^z
        m = rest
        while True:
            if (m or z) and (P := partitions(m)):
                singles = rest^m
                T = canon(((p&singles).bit_count(),(p&singles&marks).bit_count()) for p in pm)
                for blocks,c in P:
                    b = len(blocks)
                    t = canon(T+((1,1),)*b)
                    e = m.bit_count()-b
                    assert n-rk(t)==z.bit_count()+e
                    C[t,Z,blocks,e] += c
            if not m:
                break
            m = (m-1)&rest
    partitions.cache_clear()
    return tuple((t,Z,blocks,e,c) for (t,Z,blocks,e),c in C.items())

@cache
def inversion(S,q):
    if not S:
        return 1
    assert rk(S)<=R and 2<=q<=Q
    return sum(c*q**e*lower(Z,blocks,q)*inversion(t,q)
               for t,Z,blocks,e,c in flats(S))

def get(S,q):
    n = rk(S)
    z = inversion(S,q)
    h = []
    for _ in range(n):
        h.append(z % X)
        z //= X
    assert z==0 and h==h[::-1] and min(h)>0
    v = h[:]
    g = []
    for j in range((n-1)//2+1):
        a = v[j]
        g.append(a)
        for k in range(n-2*j):
            v[k+j] -= a*comb(n-1-2*j,k)
    assert not any(v)
    return tuple(h),tuple(g)

x = symbols('x')
def sturm(h):
    p = Poly.from_list(list(reversed(h)),x).sqf_part()
    seq = p.sturm()
    def V(L):
        s = [i>0 for i in L if i]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return p.degree(),V([s.LC()*(-1)**s.degree() for s in seq]),V([s.eval(0) for s in seq])

S0 = ((2,1),(3,2),(4,0))
for q in (2,3,4,8,17):
    h,g = get(S0,q)
    res = sturm(h)
    assert res==(8,8,0)
    if q==2:
        assert g==(5281596,462699155,4155666401,5993665946,768382864)
    if q==8:
        assert g==(200705423238,14203612947179,106431536233193,128990852349566,13884628102912)
    print("multipartite defining inversion",S0,"q",q,"H ascending",h,"Sturm",res,flush=True)

def states(n,lo=(1,0)):
    if n==0:
        yield ()
    for k in range(lo[0],n+1):
        for u in range(k+1):
            if (k,u)>=lo:
                for t in states(n-k,(k,u)):
                    yield ((k,u),)+t

def ev(g,f):
    return sum(v*(-f.numerator)**i*f.denominator**(len(g)-1-i) for i,v in enumerate(g))

grid = sorted({Fraction(j,8)*Fraction(2)**e for e in range(-13,10) for j in range(8,16)})
for n in range(2,9):
    polys = set()
    count = 0
    for S in states(n):
        if len(S)<2:
            continue
        if monotonic()-start>235:
            break
        # The upper recurrence proves deg_q H <= n-1: for k>=1
        # surviving blocks, a flat weight has q-degree <= n-k.
        # n evaluations give all Newton coefficients in binom(q-2,j).
        row = [get(S,q)[1] for q in range(2,n+2)]
        while row:
            polys.add(row[0])
            row = [tuple(b-a for a,b in zip(g,h)) for g,h in zip(row,row[1:])]
        count += 1
    else:
        d = (n-1)//2
        ends = min(g[0] for g in polys),min(g[-1] for g in polys)
        assert min(ends)>0
        nodes = []
        for f in grid:
            if len(nodes)>=d-1:
                break
            sg = (-1)**(1+len(nodes))
            mn = min(sg*ev(g,f) for g in polys)
            if mn>0:
                nodes.append((str(-f),mn))
        print("rank",n,"all marked shapes",count,"distinct Newton rows",len(polys),
              "endpoint minima",ends,"internal nodes and signed minima",nodes,
              "ALL-q strict",len(nodes)==max(0,d-1),"seconds",round(monotonic()-start,1),flush=True)
        continue
    print("rank",n,"incomplete; only",count,"shapes processed",flush=True)
    break
```
