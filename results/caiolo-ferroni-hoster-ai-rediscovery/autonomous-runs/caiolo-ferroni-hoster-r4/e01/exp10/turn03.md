```python
from math import comb, factorial
from functools import lru_cache
import sympy as s

t = s.Symbol("t")
R = 28
bits = factorial(R).bit_length()
mask = (1 << bits) - 1
half = s.Rational(1, 2)

def coefficients(z):
    a = []
    while z:
        a.append(z & mask)
        z >>= bits
    return a or [0]

def eval_int(a, p, depth):
    # 2^(depth*deg(a)) a(p/2^depth).
    v = a[-1]
    for j, c in enumerate(reversed(a[:-1]), 1):
        v = v*p + (c << (depth*j))
    return v

def variations(signs):
    a = [v for v in signs if v]
    return sum(v != w for v, w in zip(a, a[1:]))

def certify(A):
    m = len(A)-1
    D = max(len(a) for a in A)-1
    cols = [a + [0]*(D+1-len(a)) for a in A]
    assert cols[0][0] == 1 and not any(cols[0][1:])
    assert cols[-1][0] > 0 and min(cols[-1]) >= 0

    def sample(p, depth):
        vals = [eval_int(a, p, depth) << (depth*(D+1-len(a))) for a in A]
        P = s.Poly.from_list(vals[::-1], t, domain=s.ZZ).primitive()[1]
        assert P.degree() == m
        return P

    @lru_cache(maxsize=256)
    def at_separator(num, den):
        weights = [num**k * den**(m-k) for k in range(m+1)]
        return [sum(c*w for c, w in zip(row, weights)) for row in zip(*cols)]

    def fixed_sign(poly, sign, left, depth):
        # First use interval Horner on [left/2^depth,(left+1)/2^depth].
        lower = sign*poly[-1]
        for j, c in enumerate(reversed(poly[:-1]), 1):
            lower = lower*(left if lower >= 0 else left+1) + (sign*c << (depth*j))
        if lower > 0:
            return True

        # Translate exactly to z=2^depth*u-left, 0<=z<=1.
        b = [sign*c << (depth*(D-i)) for i, c in enumerate(poly)]
        if left:
            for i in range(D-1, -1, -1):
                for j in range(i, D):
                    b[j] += left*b[j+1]
        lower = b[-1]
        for c in reversed(b[:-1]):
            lower = c + min(0, lower)
        return lower > 0

    leaves = deepest = 0
    stack = [(0, 1)]
    while stack:
        left, depth = stack.pop()
        P = sample(2*left+1, depth+1)
        intervals = P.intervals(eps=s.Rational(1, 2048))
        if len(intervals) != m or any(k != 1 or ab[1] > 0 for ab,k in intervals):
            print("exceptional sample u =", s.Rational(2*left+1, 2**(depth+1)),
                  "polynomial =", P, "intervals =", intervals, flush=True)
            raise ArithmeticError("sample needs separate analysis")
        cuts = [(intervals[i][0][1]+intervals[i+1][0][0])/2 for i in range(m-1)]
        if all(fixed_sign(at_separator(int(v.p), int(v.q)), (-1)**(m-1-i),
                          left, depth) for i, v in enumerate(cuts)):
            leaves += 1
            deepest = max(deepest, depth)
        else:
            assert depth < 22, ("unresolved cell", left, depth)
            stack.extend([(2*left+1, depth+1), (2*left, depth+1)])

    P = sample(1, 1)
    # A primitive signed pseudo-remainder sequence avoids rational coefficient swell.
    f, g = P, P.diff().primitive()[1]
    st = [f,g]
    while g.degree() > 0:
        h = f.prem(g)
        assert not h.is_zero
        h = h.primitive()[1] * (-s.sign(g.LC())**(f.degree()-g.degree()+1))
        st.append(h)
        f, g = g, h
    vm = variations([s.sign(f.LC())*(-1)**f.degree() for f in st])
    vz = variations([s.sign(f.TC()) for f in st])
    assert vm-vz == m
    return leaves, deepest, vm, vz

# Theorem 4.1, grouped by the penultimate flat j.  With u=1/q, the
# q-powers from |mu_d| and Gaussian reciprocity cancel after normalization:
# h_r=q^(-C(r,2))*H_r = 1 + sum [r:j]_u h_j (x+...+x^(r-j-1)).
# All u-coefficients are nonnegative and at u=x=1 the sum is r!.
# Thus evaluation at u=2^bits packs each coefficient without carries.
H, row = [[1]], [1]
for r in range(1, R+1):
    row = [1] + [row[d-1]+(row[d] << (bits*d)) for d in range(1,r)] + [1]
    h = [1]+[0]*(r-1)
    for j in range(r-1):
        for i, c in enumerate(H[j]):
            b = row[j]*c
            for k in range(1,r-j):
                h[k+i] += b
    assert h == h[::-1]
    H.append(h)
    if r < 14:
        continue
    a = [coefficients(v) for v in h]
    assert sum(map(sum, a)) == factorial(r)
    D = max(map(len, a))-1
    rem = [v+[0]*(D+1-len(v)) for v in a]
    A = []
    for k in range((r-1)//2+1):
        v = rem[k].copy()
        assert not any(v[:k]) and v[k] == comb(r-1-k,k)
        w = v[k:]
        while len(w)>1 and w[-1] == 0:
            w.pop()
        A.append(w)
        for i in range(r-2*k):
            b = comb(r-1-2*k,i)
            rem[k+i] = [x-b*y for x,y in zip(rem[k+i],v)]
    assert not any(any(v) for v in rem)
    leaves, depth, vm, vz = certify(A)
    print("r =", r, "gamma degree =", len(A)-1,
          "dyadic cells covering [0,1/2] =", leaves, "maximum depth =", depth,
          "disc zeros = 0; Sturm at u=1/2:", (vm,vz), flush=True)
```
