```python
from math import comb
from functools import cache
from fractions import Fraction
from time import monotonic

# Within each block, flipping an even number of legs fixes both v and w.
# A flat without v has no doubled legs; a flat with v has no single legs.
# Thus i counts occupied legs. Shift parity p matters only in a full
# block of single legs: otherwise an empty leg can absorb a second flip.
@cache
def block_types(n, tip):
    return tuple((i, p) for i in range(n + 1)
                 for p in range(2 if not tip and i == n else 1))

@cache
def block_extensions(n, tip, i, p, newtip, j, q):
    if i > j or tip > newtip:
        return 0
    ways = comb(n - i, j - i)
    if newtip:
        return ways
    if j < n:
        return ways << (j - i)
    if i == n:
        return int(p == q)
    return ways << (j - i - 1)

def flat_types(r, k):
    v, w = (1 << r) - 1, (1 << k) - 1
    cols = [y for a in range(r) for y in (1 << a, (1 << a) ^ v)] + [v, w]
    result = []
    for tip in (0, 1):
        for i, p in block_types(k, tip):
            for j, q in block_types(r-k, tip):
                selected = (1 << (2*r)) if tip else 0
                for start, count, parity in ((0, i, p), (k, j, q)):
                    for a in range(count):
                        mask = 3 if tip else 1 << int(a == 0 and parity == 1)
                        selected |= mask << (2*(start+a))
                for extra in (0, 1):
                    mask = selected | (extra << (2*r+1))
                    piv = {}
                    def reduce(y):
                        while y and y.bit_length() in piv:
                            y ^= piv[y.bit_length()]
                        return y
                    for a, col in enumerate(cols):
                        if (mask >> a) & 1:
                            y = reduce(col)
                            if y:
                                piv[y.bit_length()] = y
                    if all((mask >> a) & 1 or reduce(col) for a, col in enumerate(cols)):
                        result.append((len(piv), tip, extra, i, p, j, q))
    return sorted(result, reverse=True)

def gamma(coef):
    a = list(coef)
    assert a == a[::-1]
    d = len(a)-1
    g = []
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1):
            a[i+j] -= g[-1]*comb(d-2*i, j)
    assert not any(a)
    return tuple(g)

@cache
def euler_gamma(r):
    a = [1]
    for n in range(2, r+1):
        a = [(j+1)*(a[j] if j < n-1 else 0) +
             (n-j)*(a[j-1] if j else 0) for j in range(n)]
    return gamma(a)

def base(r, k):
    flats = flat_types(r, k)
    assert flats[0][0] == r and flats[-1][0] == 0
    # Carry-free evaluation at X=2^bits. By Thm 4.9 each Chow coefficient
    # is bounded by 2^(r-1) times the number of maximal chains, at most
    # (2r+2)^r by the injective map to ordered tuples of cover labels.
    bits = ((1 << r)*(2*r+2)**r).bit_length()
    X = 1 << bits
    low = X-1
    W = [(-1)**d * ((X**(d+1)-1)//low) for d in range(r+1)]
    # For rank gap d, Y=(-X)^d and W=(-1)^d[1+X+...+X^d].
    # The reversed, twisted kernel is Y^{-1}A, A=(-1)^d;
    # hence H*=W^{-1}Y, W=(XY-A)/(X-1), in the incidence algebra.
    previous = []
    for rank, tip, extra, i, p, j, q in flats:
        sums = [0]*(r-rank+1)
        for R, T, E, I, P, J, Q, value in previous:
            if R <= rank or T < tip or E < extra or I < i or J < j:
                continue
            ways = (block_extensions(k,tip,i,p,T,I,P) *
                    block_extensions(r-k,tip,j,q,T,J,Q))
            sums[R-rank] += ways*value
        value = (-X)**(r-rank) - sum(s*W[d] for d,s in enumerate(sums))
        previous.append((rank, tip, extra, i, p, j, q, value))
    coef = tuple((value >> (bits*a)) & low for a in range(r))
    assert value == sum(b << (bits*a) for a,b in enumerate(coef))
    return gamma(coef), len(flats)

def scaled(g, t):
    n, d = t.numerator, t.denominator
    v, power = g[-1], 1
    for a in reversed(g[:-1]):
        power *= d
        v = n*v + power*a
    return v

def separators(polys, r):
    D = (r-1)//2
    assert all(len(g) == D+1 and g[0]>0 and g[-1]>0 for g in polys)
    for mesh in (1, 4, 16):
        cuts = []
        for e in range(-2*r-4, 2*r+5):
            for m in range(mesh, 2*mesh):
                t = -Fraction(m,mesh)*Fraction(2)**e
                sign = (-1)**(len(cuts)+1)
                if all(sign*scaled(g,t)>0 for g in polys):
                    cuts.append(t)
                    if len(cuts) == D-1:
                        return cuts
    return None

start = monotonic()
lines = triples = 0
for r in range(5, 23):
    endpoints = []
    bases = []
    nr = 0
    for k in range(2, r//2+1):
        g, size = base(r, k)
        step = euler_gamma(r)
        end = tuple(a+(1 << (r-2))*b for a,b in zip(g,step))
        endpoints.extend((g,end))
        bases.append(g)
        nr += size
        if r <= 7:
            print("base", r,k,g,"flat types",size)
    cuts = separators(endpoints, r)
    if cuts is None:
        print("NO JOINT CUTS",r,[(k,separators(endpoints[2*k-4:2*k-2],r))
                                  for k in range(2,r//2+1)],flush=True)
        break
    lines += len(bases)
    triples += len(bases)*((1 << (r-2))+1)
    if r == 7:
        print("rank 7 signed endpoint minima",
              [min((-1)**(i+1)*scaled(g,t) for g in endpoints)
               for i,t in enumerate(cuts)])
    print("r",r,"cuts",','.join(map(str,cuts)),"flat types",nr,
          "cumulative lines/triples",lines,triples,
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 185:
        break
```
