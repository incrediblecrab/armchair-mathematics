```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations, combinations_with_replacement, permutations
from math import comb, factorial, isqrt, perm, prod
import sympy as sp

# Deletion: a common m-point line and three noncollinear exclusive points
# on each side. Each edge of either exclusive triangle meets the common
# line, at a different point for each edge of that triangle. The two sets
# of three directions overlap in h points.
def add(*terms):
    return tuple(map(sum, zip(*terms)))

def mul(a, v):
    return tuple(a*x for x in v)

def gamma(low, r):
    g = []
    for k, x in enumerate(low):
        g.append(x - sum(comb(r-1-2*i, k-i)*g[i] for i in range(k)))
    return tuple(g)

def flag_weights(n):
    r, d = n-4, (n-5)//2
    f = [factorial(i) for i in range(n+1)]
    scale = 24*f[n]
    comps = []
    for a, b in combinations_with_replacement(range(r), 2):
        m = [1]*r
        m[-1] += 2
        m[a] += 1
        m[b] += 1
        comps.append(tuple(m))
    rows = []
    for m in sorted(comps):
        s = [0, *accumulate(m)]
        # Expand D^{-1}V over partial chains. A partial chain has a unique
        # increasing refinement on each block. For random labels the block
        # probability is prod_h m_h/(s_j-s_{h-1}). Scale prefix j by
        # s_j!/prod_{h<=j}m_h. Store coefficient prefix sums for [u]_x.
        pref = [[1]*(d+1)]
        for j in range(1, r+1):
            v = [0]*(d+1)
            den = 1
            for i in range(j-1, -1, -1):
                u = j-i
                den *= s[j]-s[i]
                c = f[s[j]]//(f[s[i]]*den)
                if u % 2 == 0:
                    c = -c
                width = u + (j < r)
                old = pref[i]
                for k in range(d+1):
                    v[k] += c*(old[k] - (old[k-width] if k >= width else 0))
            pref.append(list(accumulate(v)))
        z = list(gamma(v, r))
        # Change from flag compositions to permutation rank words.
        # After factoring prod m_i from each row and prod(v_i-1)! from
        # each column, the change-of-basis matrix is unit triangular.
        for tests, prev, _, _, _ in rows:
            c = 1
            for j, start, k in tests:
                avail = s[j]-start
                if avail < k:
                    c = 0
                    break
                c *= comb(avail, k)
            if c:
                for k in range(d+1):
                    z[k] -= c*prev[k]
        tests = [(i+1, s[i]+1, m[i]-1) for i in range(r) if m[i]>1]
        # Reverse-complement the dual rank word to obtain primal pivots.
        piv = sorted(n-1-j for i in range(r) for j in range(s[i]+1, s[i+1]))
        assert piv[:2] == [0, 1] and len(piv) == 4
        rows.append((tests, tuple(z), piv[2], piv[3],
                     24//prod(f[u-1] for u in m)))

    @cache
    def w(l, p):
        # Contribution of ONE point < l-line < p-plane maximal primal flag.
        v = [0]*(d+1)
        for _, z, j, k, mult in rows:
            if l < j or p < k:
                continue
            c = ((l-1)*(p-l)*(n-p)*perm(l-2, j-2)
                 * perm(p-j-1, k-j-1)*f[n-k-1]*mult)
            for i in range(d+1):
                v[i] += c*z[i]
        return tuple(v)

    def unscale(v):
        assert all(x % scale == 0 for x in v)
        return tuple(x//scale for x in v)

    return w, unscale

def uniform_gamma(n):
    r, d = n-4, (n-5)//2
    low = [comb(n-1,r-1)] + [0]*d
    euler = [1]
    for j in range(r-1):
        c = comb(n,j)*comb(n-j-1,r-j-1)
        for i, a in enumerate(euler):
            for k in range(i+1, min(d, i+r-j-1)+1):
                low[k] += c*a
        euler = [((k+1)*(euler[k] if k<len(euler) else 0)
                  + (j+1-k)*(euler[k-1] if 0<k<=len(euler) else 0))
                 for k in range(max(1,j+1))]
    return gamma(low, r)

def separators(n, g):
    if n == 14:
        return (Fraction(0), Fraction(-7,1024), Fraction(-11,128),
                Fraction(-1,2), None)
    x = sp.Symbol('x')
    iv = sp.Poly.from_list(list(g[::-1]), x).intervals(eps=sp.Rational(1,2**72))
    assert len(iv)==len(g)-1 and all(k==1 and b<0 for (a,b),k in iv)
    mids = sorted(Fraction(-(a+b)/2) for (a,b),_ in iv)
    cuts = [Fraction(0)]
    for a,b in zip(mids,mids[1:]):
        q = a*b
        v = isqrt((q.numerator << 128)//q.denominator)
        shift = max(0, v.bit_length()-8)
        v = ((v + (1<<shift)//2) >> shift) << shift
        cuts.append(Fraction(-v, 1<<64))
    return (*cuts, None)

def adjusted(g, i, cut):
    if cut is None:
        return g[-1]
    a,b = cut.as_integer_ratio()
    d = len(g)-1
    return (-1)**i * sum(v*a**j*b**(d-j) for j,v in enumerate(g))

edges = ((0,1),(0,2),(1,2))
def groups(c):
    if c not in range(3):
        return ((0,), (1,), (2,))
    a,b = edges[c]
    return ((a,b), (3-a-b,))

def directions(m, h):
    return [(groups(q), groups(q-(3-h))) for q in range(m)]

@cache
def frontier(mshort, h):
    # At one common point, selected mixed planes form a partial matching
    # of the two partitions. Across directions, a repeated cross pair is
    # exactly a repeated old line. Enumerate ALL attainable correction
    # signatures, retaining one witness each; no floating-point optimizer.
    states = {(0,0,0): ()}
    for q,(A,B) in enumerate(directions(mshort,h)):
        opts = []
        for k in range(1, min(len(A),len(B))+1):
            for aa in combinations(A,k):
                for bb in permutations(B,k):
                    planes = tuple((q,a,b) for a,b in zip(aa,bb))
                    mask = sum(1<<(3*i+j) for _,a,b in planes for i in a for j in b)
                    types = [len(a)+len(b)-2 for _,a,b in planes]
                    opts.append((mask, types.count(1), types.count(2), planes))
        new = states.copy()
        for (used,k1,k2), sel in states.items():
            for mask,i,j,extra in opts:
                if not used & mask:
                    key = (used|mask,k1+i,k2+j)
                    if key not in new:
                        new[key] = sel+extra
        states = new
    out = {}
    for (used,i,j),sel in states.items():
        key = (used.bit_count()-2*i-4*j, i, j)
        out.setdefault(key, sel)
    return out

cases = []
for n in range(14,31):
    m = n-7
    w, unscale = flag_weights(n)
    ug = uniform_gamma(n)
    assert unscale(mul(6*comb(n,3),w(2,3))) == ug
    cuts = separators(n, ug)
    ref = tuple(adjusted(ug,i,t) for i,t in enumerate(cuts))
    assert min(ref)>0

    def plane(p, longs):
        ordinary = comb(p,2)-sum(comb(l,2) for l in longs)
        return add(mul(2*ordinary,w(2,p)), *(mul(l,w(l,p)) for l in longs))

    def join(l):
        return plane(l+1, (l,) if l>2 else ())

    delta = []
    for k in range(3):
        p = k+3
        long = (3,)*k
        ordinary = comb(p,2)-3*k
        delta.append(unscale(add(plane(p+1,long), mul(-1,plane(p,long)),
                                 mul(-ordinary,join(2)), mul(-k,join(3)))))
    for h in range(4):
        hist = Counter(len(a)+len(b)-2 for A,B in directions(m,h)
                       for a in A for b in B)
        ordinary = comb(n-1,2)-comb(m,2)-6*comb(3,2)
        free = unscale(add(mul(2,plane(m+3,(m,3,3,3))),
                           mul(ordinary,join(2)), mul(6,join(3)), join(m),
                           *(mul(c,plane(k+3,(3,)*k)) for k,c in hist.items())))
        # Three ordinary directions suffice: any subset of the remaining
        # edges of K_{3,3} is a union of at most three matchings.
        F = frontier(min(m,6-h+3),h)
        for i,t in enumerate(cuts):
            v = adjusted(free,i,t)
            cases.append((Fraction(v,ref[i]), n,h,i,t,ref[i],v,
                          tuple(adjusted(z,i,t) for z in delta), F,free,delta))
    print("prepared", n, "uniform checks passed", flush=True)

weak = None
weak14 = None
bad = []
eroded = 0
for margin,n,h,i,t,ref,v,ds,F,free,delta in sorted(cases,key=lambda s:s[0]):
    best,sig = min((v+sum(a*b for a,b in zip(sig,ds)),sig) for sig in F)
    eroded += best<v
    g = add(free, *(mul(c,z) for c,z in zip(sig,delta)))
    assert adjusted(g,i,t)==best
    row = (Fraction(best,ref), n,h,i,t, margin, sig, F[sig], free, g)
    if weak is None or row[0]<weak[0]:
        weak = row
    if n==14 and (weak14 is None or row[0]<weak14[0]):
        weak14 = row
    if best<=0:
        bad.append(row)
print("profiles, tests, eroded, nonpositive:", 17*4,len(cases),eroded,len(bad))
print("weakest:", weak)
print("weakest n=14:", weak14)
for row in bad[:8]:
    print("separator failure, NOT a counterexample:",row)
```
