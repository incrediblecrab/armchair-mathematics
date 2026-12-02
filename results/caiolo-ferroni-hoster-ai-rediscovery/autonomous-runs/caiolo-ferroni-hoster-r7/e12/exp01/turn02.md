```python
from math import comb, gcd
from fractions import Fraction
from collections import defaultdict, Counter

# Extend the same search to every prime-power q. For q >= 9 and k <= 8,
# the saturated projective dimensions are exactly h >= 2. Thus each flag
# count is polynomial in q on this range. Its degree is <= (a-1)(R-1):
# if h_1 < ... < h_s < h_{s+1}=a are its projective dimensions and j
# is the largest Boolean size below h_1, the degree is bounded by
# j(h_1-1) + sum h_i(h_{i+1}-h_i). Both j and every h_i are <= R-1.
# With no projective flat, the bound is just j(a-1).

def trim(v):
    while len(v) > 1 and not v[-1]:
        v.pop()
    return tuple(v)

W = [(1,), (-1,1)]
for ell in range(2,17):
    w = [0]*(ell+1)
    for i,c in enumerate(W[-1]):
        w[i] -= c
    for i,c in enumerate(W[-2]):
        w[i+1] -= c
    W.append(trim(w))

def join(r, lower, final):
    out = [0]*(r+1)
    for j,p in enumerate(lower[:r]):
        gap = r-1-j
        forbid = int(final and gap > 0)
        w = W[gap-forbid]
        for i,c in enumerate(p):
            if forbid:
                c = -c
            for b,v in enumerate(w):
                out[i+b] += c*v
    return trim(out)

boolean = [(1,)]
for r in range(1,17):
    boolean.append(join(r, [[comb(r,j)*c for c in boolean[j]]
                             for j in range(r)], False))

def gammas(q):
    N = [(q**h-1)//(q-1) for h in range(10)]
    G, span = [[1]], [[1]+[0]*16]
    for h in range(1,10):
        G.append([1]+[G[h-1][i-1]+q**i*G[h-1][i]
                       for i in range(1,h)]+[1])
        span.append([comb(N[h],j)-sum(G[h][i]*span[i][j] for i in range(h))
                     for j in range(17)])
    result = {}
    for k in range(1,9):
        proj = {}
        for h in range(2,10):
            cap = min(N[h],h+k)
            lower = []
            for j in range(cap):
                n = sum(G[h][i]*span[i][j]
                        for i in range(max(0,j-k+1),min(h,j)+1))
                p = [n*c for c in boolean[j]]
                i = j-k
                if i in proj:
                    for b,c in enumerate(proj[i]):
                        p[b] += G[h][i]*c
                lower.append(p)
            if h >= 3:
                for r in range(5,cap+1):
                    result[h,k,r] = join(r,lower,True)
            if h < 9 and N[h]-h >= k:
                proj[h] = join(cap,lower,False)
    return result

old = {
    5:[(1,4)], 6:[(25,256)], 7:[(11,256),(19,32)],
    8:[(5,256),(1,4)], 9:[(9,2048),(17,128),(31,32)],
    10:[(9,2048),(19,256),(7,16)],
    11:[(9,4096),(23,512),(1,4),(23,16)],
    12:[(17,16384),(7,256),(5,32),(11,16)]
}

# For each rank, store the nonzero Newton coefficient polynomials and
# the exceptional small-field polynomials. Positive rescaling is harmless.
# Weak probe inequalities suffice except for the zeroth Newton coefficient
# of each parameter triple and for each exceptional field.
bags = defaultdict(dict)
def store(r,p,strict):
    p = tuple(p)
    g = gcd(*p)
    if g:
        p = tuple(c//g for c in p)
        bags[r][p] = bags[r].get(p,False) or strict
    else:
        assert not strict

small, triples, terms = Counter(), Counter(), Counter()
for q in (2,3,4,5,7,8):
    polys = gammas(q)
    if q == 2:
        assert polys[4,1,5] == (776,9382,4396)
    for (a,k,r),p in polys.items():
        store(r,p,True)
        small[r] += 1

data = defaultdict(list)
for q in range(9,9+8*16+2):
    for (a,k,r),p in gammas(q).items():
        if q <= 9+(a-1)*(r-1)+1:
            data[a,k,r].append(p)

for (a,k,r),values in data.items():
    D = (a-1)*(r-1)
    m = (r-1)//2
    assert len(values) == D+2 and all(len(p)==m+1 for p in values)
    triples[r] += 1
    cols = []
    for col in zip(*values):
        v = list(col)
        dif = []
        while v:
            dif.append(v[0])
            v = [y-x for x,y in zip(v,v[1:])]
        assert dif.pop() == 0
        cols.append(dif)
    for ell,p in enumerate(zip(*cols)):
        if any(p):
            terms[r] += 1
        store(r,p,ell == 0)

def weights(x,m):
    a,b = x.numerator,x.denominator
    return tuple((-a)**i*b**(m-i) for i in range(m+1))

def passes(items,w,sign):
    for p,strict in items:
        v = sign*sum(c*z for c,z in zip(p,w))
        if v < int(strict):
            return False
    return True

grid = [Fraction(s,16)*Fraction(2)**e for e in range(-27,9) for s in range(16,32)]
certified = []
for r in sorted(bags):
    m = (r-1)//2
    items = list(bags[r].items())
    ends = all(p[0] >= int(strict) and len(p)==m+1 and p[-1] >= int(strict)
               for p,strict in items)
    probes = [Fraction(a,b) for a,b in old.get(r,[])]
    def valid(xs):
        return len(xs)==m-1 and all(passes(items,weights(x,m),(-1)**j)
                                    for j,x in enumerate(xs,1))
    if not valid(probes):
        # Select one interior dyadic rational from each common sign interval.
        probes = []
        start = 0
        for j in range(1,m):
            sign = (-1)**j
            while start < len(grid) and not passes(items,weights(grid[start],m),sign):
                start += 1
            if start == len(grid):
                break
            end = start+1
            while end < len(grid) and passes(items,weights(grid[end],m),sign):
                end += 1
            probes.append(grid[(start+end-1)//2])
            start = end
    ok = ends and valid(probes)
    if ok:
        certified.append(r)
    print("rank",r,"all-q",ok,"endpoints",ends,
          "triples",triples[r],"nonzero Newton terms",terms[r],
          "small-field cases",small[r],"probes",','.join(map(str,probes)),flush=True)

print("certified ranks",certified,"totals (triples, nonzero terms, small cases)",
      sum(triples.values()),sum(terms.values()),sum(small.values()))
```
