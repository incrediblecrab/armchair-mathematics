```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

rng = Random(1105)

# V and B are stored as lists of columns. With c_j = 1-4*sum(v_j),
# set w_j = c_j*z_j and b_j = v_j/c_j. Then sum(w)=0 gives u=0.
def normalize(R, V):
    inv = [pow(1 - 4*sum(v), -1, R) for v in V]
    B = [tuple(x*a % R for x in v) for v, a in zip(V, inv)]
    assert len(set(B)) == len(set(V))
    return inv, B

def evaluate(R, V, inv, w):
    assert sum(w) % R == 0
    z = tuple(a*x % R for a, x in zip(inv, w))
    vz = tuple(sum(v[i]*x for v, x in zip(V, z)) for i in range(5))
    t = tuple(-x % R for x in vz)
    assert all((a+b) % R == 0 for a, b in zip(t, vz))
    L = 4*sum(t) + sum(z)
    assert L % R == 0
    return L//R, z, t

def certify(R, V, result):
    ell, z, t = result
    H = 20 - ell
    assert 0 <= H <= 15
    h = tuple(min(3, max(0, H-3*j)) for j in range(5))
    basis = tuple(4*x for x in t)
    lifts = tuple(x+R*y for x, y in zip(z, h))
    assert all(0 <= x < 4*R for x in basis+lifts)
    assert sum(basis) + sum(lifts) == 20*R
    sums = tuple(basis[i] + 4*sum(v[i]*x for v, x in zip(V, lifts))
                 for i in range(5))
    assert all(s % (4*R) == 0 for s in sums)
    return basis, lifts, tuple(s//(4*R) for s in sums)

def admissible(R, V):
    return (len(set(V)) == 5 and all(any(v) for v in V)
            and sum(map(sum, V)) % 4 == 2
            and all(sum((x-y) % 2 for x, y in zip(v, u)) <= 1
                    for v, u in combinations(V, 2)))

def search(R, V):
    inv, B = normalize(R, V)
    for j, k in combinations(range(5), 2):
        delta = [x-y for x, y in zip(B[j], B[k])]
        if sum(x % R != 0 for x in delta) < 2:
            continue
        M = 2
        while sum(x % M != 0 for x in delta) < 2:
            M *= 2
        w = [0]*5
        w[j], w[k] = R//M, -R//M
        result = max(evaluate(R, V, inv, w),
                     evaluate(R, V, inv, [-x for x in w]))
        certify(R, V, result)
        return "pair", result[0]

    # All normalized columns now lie on a single coordinate line.
    assert sum(len({v[i] for v in B}) > 1 for i in range(5)) == 1
    for _ in range(8192):
        w = [rng.randrange(R) for _ in range(4)]
        result = evaluate(R, V, inv, w + [-sum(w)])
        if 5 <= result[0] <= 20:
            certify(R, V, result)
            return "line", result[0]
    raise RuntimeError(("no line witness in sample", R, V))

def draw(R, line):
    while True:
        a = [rng.randrange(R) for _ in range(5)]
        i = rng.randrange(5)
        B = []
        for d in rng.sample(range(8), 5):
            b = a.copy()
            if line:
                b[i] += d*(R//8)
            else:
                b = [x+(R//8)*rng.randrange(8) for x in b]
                b[i] += d
            B.append(tuple(x % R for x in b))
        V = [tuple(x*pow(1+4*sum(b), -1, R) % R for x in b) for b in B]
        if admissible(R, V):
            assert normalize(R, V)[1] == B
            return V

for R in (16, 32, 64, 256, 4096):
    stats = Counter(search(R, draw(R, line))
                    for line in (False, True) for _ in range(32))
    print("R", R, "verified witnesses by (branch, unpadded length/R):",
          sorted(stats.items()))

# Exhaust the u=0 kernel for the smallest R and smallest possible
# image order D of the varying coordinate in the line case.
R = 16
V = [(2*j, 2, 0, 0, 0) for j in range(5)]
assert admissible(R, V)
inv, B = normalize(R, V)
hist, first = Counter(), None
for p in product(range(R), repeat=4):
    result = evaluate(R, V, inv, p + (-sum(p),))
    ell = result[0]
    hist[ell] += 1
    if 5 <= ell <= 20 and first is None:
        first = certify(R, V, result)
mean = Fraction(sum(k*n for k, n in hist.items()), R**4)
print("exhaustive line histogram:", sorted(hist.items()), "exact mean:", mean)
print("first certificate (basis counts, lift counts, coordinate sums/q):", first)
assert mean == Fraction(5*(R-1), 2*R) + Fraction(2*(8-1), 8)

# Bounds for the pair branch: old rows are already nonzero mod M/2;
# newly nonzero rows each contribute exactly 2R to the unpadded length.
types = [(m, old) for m in range(2, 6) for old in (0, 1)]
print("pair bounds: max(L(w),L(-w))/R is at least",
      min((4*m+2)//2 for m, old in types),
      "and strictly below",
      max(4*old+2*(m-old)+2 for m, old in types))
```
