```python
from itertools import product, permutations, combinations
from collections import Counter
from math import prod

# Bit i means + on ABCDEFXYZ[i]. The distinguished lift element is bit 9.
names = "ABCDEFXYZ"
P = [(0,0,1), (1,0,1), (3,0,1), (0,1,1), (2,1,1), (7,1,1),
     (2,1,3), (21,3,10), (19,2,7)]
I, g = 511, 512
pc = int.bit_count

def det(a,b,c):
    x,y,z = a
    u,v,w = b
    h,i,j = c
    return x*(v*j-w*i) - y*(u*j-w*h) + z*(u*i-v*h)

chi = {}
for a in product(range(9), repeat=3):
    d = det(*(P[i] for i in a))
    if sorted(a) == [6,7,8]:
        assert d == 0
        d = (-1)**sum(x > y for x,y in combinations(a,2))
    chi[a] = (d > 0) - (d < 0)

bases = [a for a in chi if chi[a]]
for x in bases:
    for y in bases:
        assert any(chi[y[i],x[1],x[2]] * chi[y[:i]+(x[0],)+y[i+1:]]
                   == chi[x]*chi[y] for i in range(3))

def mask(a):
    return sum(1 << i for i in a)

triples = list(combinations(range(9),3))
lines = [mask(a) for a in triples if not chi[a]]
basis_masks = [mask(a) for a in triples if chi[a]]
cc = set()
for i,j in combinations(range(9),2):
    p = mask(k for k in range(9) if chi[i,j,k] > 0)
    n = mask(k for k in range(9) if chi[i,j,k] < 0)
    cc.update(((p,n),(n,p)))

# A word is a tope iff its conformal cocircuits cover its support.
D = []
for w in range(I+1):
    support = 0
    for p,n in cc:
        if not (p & ~w or n & w):
            support |= p | n
    if support == I:
        D.append(w)
assert len(D) == 58 and len(lines) == 8

tag, patch = {}, {}
for L in lines:
    outside = I ^ L
    poles = sorted(p for p,n in cc if (p|n) == outside)
    assert len(poles) == 2 and poles[0] ^ poles[1] == outside
    for pole in poles:
        six = [u for u in D if u & outside == pole]
        missing = [w for w in range(I+1) if w & outside == pole and w not in six]
        assert len(six) == 6 and len(missing) == 2 and missing[0]^missing[1] == L
        for w in missing:
            assert w not in tag and w not in D
            tag[w] = (L,w&L,pole)
            patch[w] = {k: [u for u in six if pc(u^w) == k] for k in (1,2)}
            assert all(len(v) == 3 for v in patch[w].values())
assert len(tag) == 32

# For s=1+q^2+q^4, test the proposed projection with coefficients
# (q+q^3)/s on the three distance-one words and -q^2/s on the other three.
# Return the integer coefficient vector of s times the residual pairing.
def residual(w,y):
    a = [0]*14
    d = pc(w^y)
    for k in (0,2,4):
        a[d+k] += 1
    for u in patch[w][1]:
        k = pc(u^y)
        a[k] -= 1
        a[k+2] -= 1
    for u in patch[w][2]:
        a[pc(u^y)+2] += 1
    return a

for w in tag:
    for y in D:
        assert not any(residual(w,y)), (w,y,"direction")
for w in tag:
    for y in tag:
        expected = [0]*14
        if tag[w][0] == tag[y][0]:
            d = pc(w^y)
            expected[d:d+5] = [1,0,-2,0,1]
        assert residual(w,y) == expected, (w,y,"residual block")

options = [sorted({a for J,a,p in tag.values() if J == L}) for L in lines]
assert all(len(a) == 2 for a in options)
nsel = 0
for choice in product(*options):
    selected = dict(zip(lines,choice))
    chosen = [w for w,(L,a,p) in tag.items() if a == selected[L]]
    assert len(chosen) == 16
    for L in lines:
        x,y = (w for w in chosen if tag[w][0] == L)
        assert x^y == I^L and pc(x^y) == 6
    nsel += 1
print("Positive resolution: chirotope exchange passed; circuit lines:",
      ["".join(names[i] for i in range(9) if L>>i&1) for L in lines])
print("Direction words:", D)
print("Exact residual checks:", len(D)*len(tag), "direction;",
      sum(tag[x][0] != tag[y][0] for x,y in combinations(tag,2)),
      "distinct-line unordered pairs; all same-line entries passed.")
print("Formal one-sign-per-line selections:", nsel,
      "; each gives eight 2x2 blocks, diagonal (1-t)^2/(1+t+t^2), off-diagonal q^6 times diagonal.")

# Flat and minor calculations. Coefficients of characteristic polynomials
# are in ascending order, computed by the signed subset expansion.
def subsets(s):
    u = s
    while True:
        yield u
        if not u:
            break
        u = (u-1)&s

def char(R,lo,hi):
    c = [0]*(R[hi]-R[lo]+1)
    for a in subsets(hi^lo):
        c[R[hi]-R[lo|a]] += (-1)**pc(a)
    return c

def beta(c):
    return (-1)**(len(c)-2)*sum(i*v for i,v in enumerate(c)) if len(c)>1 else 0

def topes(c):
    return sum((-1)**(len(c)-1-i)*v for i,v in enumerate(c))

def flats(R,hi):
    return [a for a in subsets(hi) if all(R[a|b]>R[a]
            for b in (1<<i for i in range(hi.bit_length())) if not a&b)]

N = [min(pc(a),2) + int(any(a&b == b for b in basis_masks)) for a in range(I+1)]
E = I|g
M = [N[a&I]+1 if a&g else min(pc(a),N[a]+1) for a in range(E+1)]
FN, FM = flats(N,I), flats(M,E)
central, affine, rhs = Counter(), Counter(), Counter()
for L in FN:
    if L:
        e = beta(char(N,0,L))*topes(char(N,L,I))
        if e:
            central[pc(L)] += e
    if L != I:
        dualrank = pc(L)-N[L]
        mu = (-1)**dualrank * sum((-1)**pc(a) for a in subsets(L)
             if pc(a)+N[L^a]-N[L] == dualrank)
        e = beta(char(N,L,I))*mu
        if e:
            rhs[pc(I^L)] += e
for F in FM:
    if F and not F&g:
        h = topes(char(M,F,E))
        assert h%2 == 0
        e = beta(char(M,0,F))*(h//2)
        if e:
            affine[pc(F)] += e
B = beta(char(M,0,E))
feasible = topes(char(M,0,E))//2
strata = {}
for L in FN:
    if L != I:
        local = L|g
        n = beta(char(M,0,local))*topes(char(N,L,I))
        if n:
            strata[L] = n
        if L in lines:
            assert all(M[a] == min(pc(a),3) for a in subsets(local))  # U_{3,4}
assert strata == {0:58, **{L:2 for L in lines}}
assert feasible-B == sum(strata.values())
print("chi_N ascending:", char(N,0,I), "; feasible, unbounded, bounded:",
      feasible, sum(strata.values()), B)
print("Exponents for factors 1-t^k: direction determinant", dict(sorted(central.items())),
      "; full affine determinant (central theorem at b_g=0)", dict(affine))
print("Published RHS exponents of [k]_t:", dict(sorted(rhs.items())))

# Independent polynomial certificate for the 58x58 direction determinant:
# antipodal splitting gives two 29x29 integer determinants at each node.
def bareiss(a):
    n = len(a)
    prev = sign = 1
    for k in range(n-1):
        if not a[k][k]:
            j = next((j for j in range(k+1,n) if a[j][k]), None)
            if j is None:
                return 0
            a[k],a[j] = a[j],a[k]
            sign = -sign
        row = a[k]
        piv = row[k]
        for j in range(k+1,n):
            v = a[j]
            f = v[k]
            for h in range(k+1,n):
                v[h] = (piv*v[h]-f*row[h])//prev
        prev = piv
    return sign*a[-1][-1]

half = [x for x in D if x < (I^x)]
assert len(half)*2 == len(D) and all((I^x) in D for x in half)
dist = [[pc(x^y) for y in half] for x in half]
bound = max(9*len(D)//2, sum(k*v for k,v in central.items()))
for q in range(bound+1):
    powers = [q**i for i in range(10)]
    v = prod(bareiss([[powers[d]+s*powers[9-d] for d in row] for row in dist])
             for s in (1,-1))
    assert v == prod((1-q**(2*k))**e for k,e in central.items()), q
print("Direct central determinant: matched at", bound+1,
      "distinct t=q^2 nodes, degree bound in t", bound)

# Each selected residual block contributes
# ((1-t)^3/(1-t^3))^2 (1-t^6).
unbounded = central.copy()
unbounded.update({1:6*len(lines), 3:-2*len(lines), 6:len(lines)})
sq = unbounded.copy()
sq.subtract(affine)
sq[1] += 3*B
target = rhs.copy()
target[1] -= sum(rhs.values())
assert sq == target
print("Unbounded determinant exponents:", {k:v for k,v in sorted(unbounded.items()) if v})
print("Jacobi + inverse identity: det S_q exponents of (1-t^k):",
      {k:v for k,v in sorted(sq.items()) if v}, "; agrees identically with (2).")
```
