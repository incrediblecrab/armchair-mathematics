```python
from functools import cache
from itertools import product, combinations
from math import prod, comb
from fractions import Fraction as Q
from collections import Counter
import sympy as sp

m = (3, 4, 5)
B = list(product(*(range(1, n + 1) for n in m)))
d = {b: sum(m) - sum(b) for b in B}
level = [[b for b in B if d[b] == k] for k in range(10)]
exp = [tuple(n - v for n, v in zip(m, b)) for b in B]

@cache
def stir(n, k):
    if k == 0 or k > n:
        return int(n == k)
    return stir(n-1, k-1) + k*stir(n-1, k)

N = {(b,c): prod(stir(v,w) for v,w in zip(b,c)) for b in B for c in B}

@cache
def prefix(b, mask):
    # Balanced chains ending at type b, with the telescoping gain monomial removed.
    if not mask:
        return N[m,b]
    k = mask.bit_length()
    rest = mask ^ (1 << (k-1))
    return sum(prefix(a, rest)*N[a,b] for a in level[k])

@cache
def suffix(b, mask):
    # All selected flats here contain u: bit k is projected rank k.
    if not mask:
        return 1
    bit = mask & -mask
    k = bit.bit_length()-1
    return sum(N[b,c]*suffix(c, mask ^ bit) for c in level[k])

# f[T][i] is the coefficient of q^exp[i] in the rank-selected flag count.
# Split each flag at its last balanced flat, possibly the bottom.
f = []
for T in range(512):
    row = []
    for b in B:
        k = d[b]
        if k and not (T & (1 << (k-1))):
            row.append(0)
        else:
            lo = T & ((1 << max(0,k-1))-1)
            hi = (T >> k) << k
            row.append(prefix(b,lo)*suffix(b,hi))
    f.append(row)

beta = [v[:] for v in f]
for i in range(9):
    bit = 1 << i
    for T in range(512):
        if T & bit:
            beta[T] = [a-b for a,b in zip(beta[T], beta[T^bit])]
stable = [S for S in range(256) if not S & (S << 1)]
raw = {a: tuple(sum(beta[511^S][i] for S in stable if S.bit_count() == j)
                for j in range(5)) for i,a in enumerate(exp)}

def mon(q,a):
    return prod(v**k for v,k in zip(q,a))

def gamma(q):
    return tuple(sum(mon(q,a)*v[j] for a,v in raw.items()) for j in range(5))

# Independent geometric checksum: all characteristic coefficients, not only mu.
def char_from_flags(q):
    weights = [mon(q,a) for a in exp]
    F = [sum(w*n for w,n in zip(weights,row)) for row in f]
    vals = [1]
    for k in range(1,11):
        bit = 1 << (k-1)
        vals.append(sum((-1)**(T.bit_count()+1)*F[(T|bit) if k<10 else T]
                        for T in range(bit)))
    return vals

t = sp.symbols("t")
def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a,b in zip(s,s[1:]))

grid = (2,4,16)
roots, sturms, failures = {}, Counter(), []
for q in product(grid,repeat=3):
    expected = [1]
    for v in [1] + [j*h for n,h in zip(m,q) for j in range(1,n)]:
        expected = [a-v*b for a,b in zip(expected+[0], [0]+expected)]
    assert char_from_flags(q) == expected
    g = gamma(q)
    p = sp.Poly.from_list(list(reversed(g)),t)
    seq = p.sturm()
    V = (variations([sp.sign(h.LC())*(-1)**h.degree() for h in seq]),
         variations([sp.sign(h.eval(0)) for h in seq]),
         variations([sp.sign(h.LC()) for h in seq]))
    sq = p.gcd(p.diff()).degree() == 0
    sturms[(V,sq)] += 1
    if not (p.degree()==4 and sq and V[0]-V[1]==4 and g[0]>0):
        H = sum(g[j]*t**j*(1+t)**(9-2*j) for j in range(5))
        failures.append((q,g,sp.Poly(H,t).all_coeffs(),V,sq))
    else:
        roots[q] = [(-hi,-lo) for (lo,hi),mult in
                    reversed(p.intervals(eps=sp.Rational(1,10**12)))]
print("grid Sturm (at -inf,0,+inf; squarefree):",sturms,"failures:",failures)
for q in [(2,2,2),(2,4,16),(16,4,2),(16,16,16)]:
    print("q, ascending gamma:", q, gamma(q))
if len(roots)==27:
    for axis in range(3):
        patterns = Counter()
        for q,I in roots.items():
            idx = grid.index(q[axis])
            if idx == 2:
                continue
            q2 = list(q)
            q2[axis] = grid[idx+1]
            J = roots[tuple(q2)]
            patterns[tuple(1 if b<c else -1 if d0<a else 0
                           for (a,b),(c,d0) in zip(I,J))] += 1
        print("root-magnitude movements, axis",axis+1,patterns)

# Translate each monomial exactly to the ordinary power basis in q_i-2.
shift = {}
for e in exp:
    acc = [0]*5
    for a,v in raw.items():
        if all(i<=j for i,j in zip(e,a)):
            w = prod(comb(j,i)*2**(j-i) for i,j in zip(e,a))
            for k in range(5):
                acc[k] += w*v[k]
    shift[e] = tuple(acc)
assert shift[(0,0,0)] == gamma((2,2,2))
for q in product(grid, repeat=3):
    s = tuple(i-2 for i in q)
    assert gamma(q)==tuple(sum(mon(s,e)*v[j] for e,v in shift.items()) for j in range(5))

def cutnums(y):
    a,b = y.numerator,y.denominator
    return [sum(c*(-a)**j*b**(4-j) for j,c in enumerate(v)) for v in shift.values()]

def common_cuts(ys):
    vals = {y:cutnums(y) for y in ys}
    neg = [y for y,v in vals.items() if max(v)<0]
    pos = [y for y,v in vals.items() if min(v)>0]
    triples = [(a,b,c) for a,c in combinations(sorted(neg),2) for b in pos if a<b<c]
    if not triples:
        return None
    def score(y):
        a,b = y.numerator,y.denominator
        return min(Q(abs(z),sum(abs(c)*a**j*b**(4-j) for j,c in enumerate(v)))
                   for z,v in zip(vals[y],shift.values()))
    scores = {y:score(y) for y in set(neg+pos)}
    return max(triples,key=lambda triple:(min(scores[y] for y in triple),
                                          sum(scores[y] for y in triple)))

cuts = common_cuts([Q(2)**k for k in range(-18,6)])
if cuts is None:
    cuts = common_cuts(sorted({Q(2)**k*Q(j,8) for k in range(-18,6) for j in range(8,16)}))
print("common cuts y for G(-y):", cuts)
if cuts:
    signedrows = [[v[0] for v in shift.values()]]
    signedrows.extend([[(-1)**i*z for z in cutnums(y)] for i,y in enumerate(cuts,1)])
    signedrows.append([v[4] for v in shift.values()])
    for name,row in zip(("constant","cut1","cut2","cut3","leading"),signedrows):
        print(name,"min coefficient, exponent, constant term, #positive:",
              min(row),exp[row.index(min(row))],row[exp.index((0,0,0))],sum(v>0 for v in row))
else:
    for k in range(-12,4):
        z = cutnums(Q(2)**k)
        print("dyadic exponent",k,"negative/zero/positive",
              sum(v<0 for v in z),z.count(0),sum(v>0 for v in z))
```
