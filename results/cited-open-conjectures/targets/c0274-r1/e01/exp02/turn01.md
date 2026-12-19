```python
from itertools import combinations
from math import prod
from fractions import Fraction
from functools import cache

labels = "ABCabcXYZ"
I = tuple(range(9))
E = 511
cube = set(range(256))
divisors = (2, 3, 5, 7, 11, 13, 17, 19)
den = [prod(d for j, d in enumerate(divisors) if m >> j & 1) for m in range(256)]
D = den[255]
c = prod(Fraction(d*d - 1, d*d) for d in divisors)
points = [(0,0,1), (1,0,1), (4,0,1), (0,1,1), (3,1,1), (11,1,1),
          (3,1,4), (44,4,15), (41,3,11)]

def det3(a, b, c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))

def parity(seq):
    return (-1)**sum(a > b for j, a in enumerate(seq) for b in seq[j+1:])

def mask(seq):
    return sum(1 << i for i in seq)

def name(m):
    return ''.join(labels[i] for i in I if m >> i & 1)

def subset(a, b):
    return a & b == a

raw = {}
for h in combinations(I, 3):
    v = det3(*(points[i] for i in h))
    raw[h] = (v > 0) - (v < 0)
assert raw[6,7,8] == 0

def dual_topes(resolution):
    chi = raw.copy()
    chi[6,7,8] = resolution
    nonbases = [set(h) for h in chi if not chi[h]]
    assert len(nonbases) == 8 and all(len(a & b) <= 1 for a,b in combinations(nonbases, 2))

    def ch(*h):
        return parity(h) * chi[tuple(sorted(h))]

    for e in I:
        for i,j,k,l in combinations([a for a in I if a != e], 4):
            gp = {ch(e,i,j)*ch(e,k,l), -ch(e,i,k)*ch(e,j,l), ch(e,i,l)*ch(e,j,k)}
            assert gp == {0} or {-1,1} <= gp, (resolution,e,i,j,k,l,gp)

    dual = {}
    for h in combinations(I, 6):
        g = tuple(i for i in I if i not in h)
        dual[h] = parity(h+g)*chi[g]

    cocircuits = set()
    for h in combinations(I, 5):
        p = n = 0
        for e in I:
            if e not in h:
                seq = h+(e,)
                v = parity(seq)*dual[tuple(sorted(seq))]
                if v == 1: p |= 1 << e
                if v == -1: n |= 1 << e
        if p | n:
            cocircuits.update(((p,n), (n,p)))

    T, U = set(), set()
    for m in sorted(cube):
        t = 2*m+1  # bit set means positive; A is always positive
        support, infinity_face = 0, False
        for p,n in cocircuits:
            if subset(p,t) and not (n & t):
                support |= p | n
                infinity_face |= not ((p | n) & 1)
        if support == E:  # conformal composition of cocircuits is the full sign vector
            T.add(m)
            if infinity_face: U.add(m)
    return T, U, frozenset(mask(h) for h,v in dual.items() if v)

def flat_product(bases):
    rank = [max((s & h).bit_count() for h in bases) for s in range(E+1)]
    flats = [s for s in range(E+1)
             if all(rank[s | (1 << i)] > rank[s] for i in I if not s >> i & 1)]
    @cache
    def mu(a,b):
        if a == b: return 1
        return -sum(mu(a,h) for h in flats if h != b and subset(a,h) and subset(h,b))
    def beta(a,b):
        d = rank[b]-rank[a]
        return (-1)**(d-1)*sum(mu(a,h)*(rank[b]-rank[h]) for h in flats
                                 if subset(a,h) and subset(h,b))
    w = {s: beta(0,s)*beta(s,E) for s in flats if s not in (0,E)}
    rhs = Fraction(1)
    for s,k in w.items():
        if k:
            d = den[((E ^ s) if s & 1 else s) >> 1]
            rhs *= Fraction(d*d-1, d*d)**(k if s & 1 else -k)
    print("Nonzero flat weights:", [(name(s),k) for s,k in w.items() if k])
    return rhs

def scaled_det(S):
    # Bareiss on the integer matrix D*K[S,S], K[x,y]=1/den[x xor y].
    S = sorted(S)
    a = [[D//den[x^y] for y in S] for x in S]
    prev = 1
    for k in range(len(S)-1):
        row = a[k]
        pivot = row[k]
        assert pivot > 0  # K is positive definite
        for i in range(k+1,len(S)):
            r = a[i]
            q = r[k]
            for j in range(k+1,len(S)):
                r[j], rem = divmod(r[j]*pivot-q*row[j], prev)
                assert rem == 0
        prev = pivot
    return a[-1][-1]

prime = 1000000007
def residue(x):
    return x.numerator * pow(x.denominator,-1,prime) % prime

results = {}
for sign in (+1,-1):
    T,U,bases = dual_topes(sign)
    if not results:
        common_bases = bases
        rhs = flat_product(bases)
        print("Exact RHS:", rhs, "residue:", residue(rhs))
    else:
        assert bases == common_bases
    # K^{-1} is K conjugated by the diagonal parity signs, divided by c.
    # Jacobi on the entire cube reduces det K[U]/det K[T] to two small minors.
    k = len(T)-len(U)
    ratio = Fraction(scaled_det(cube-U), scaled_det(cube-T)*D**k) / c**k
    print("XYZ sign:", sign, "feasible/bounded/unbounded:", (len(T),k,len(U)))
    print("Bounded positive-sign masks (B is bit 0):", sorted(T-U))
    print("Exact Jacobi ratio:", ratio, "residue:", residue(ratio), "equals RHS:", ratio == rhs)
    results[sign] = (T,U,ratio)

Tp,Up,rp = results[1]
Tm,Um,rm = results[-1]
print("Unbounded masks exclusive to + and - respectively:", sorted(Up-Um), sorted(Um-Up))
print("Exact difference of ratios:", rp-rm)
```
