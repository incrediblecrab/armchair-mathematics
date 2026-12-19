```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
import numpy as np

def sign(k):
    return 1 - 2 * (k % 2)

def mask(I):
    return sum(1 << i for i in I)

def subs(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

def chi(T, I):
    if len(set(I)) != len(I):
        return 0
    return sign(sum(x > y for x, y in combinations(I, 2))) * T[tuple(sorted(I))]

def lex(T, n, r, order):
    U = T.copy()
    for I in combinations(range(n), r - 1):
        U[I + (n,)] = next((v for i in order if (v := chi(T, I + (i,)))), 0)
    return U

def dual(T, n, r):
    U = {}
    for I in combinations(range(n), n - r):
        J = tuple(i for i in range(n) if i not in I)
        U[I] = sign(sum(x > y for x in I for y in J)) * T[J]
    return U

# Internal labels 0,...,8 are Ringel's 1,...,9; copy=9, u=10, v=11, g=12.
seed = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
R = dict(zip(combinations(range(9), 3), (1 if c == "+" else -1 for c in seed), strict=True))
for i in range(9):
    for a,b,c,d in combinations([j for j in range(9) if j != i], 4):
        def s(x,y):
            return chi(R, (i,x,y))
        assert {s(a,b)*s(c,d), -s(a,c)*s(b,d), s(a,d)*s(b,c)} == {-1,1}

copy = lex(R, 9, 3, [0])
coloop = {I: copy[I[:-1]] if I[-1] == 10 else 0 for I in combinations(range(11), 4)}
N = lex(coloop, 11, 4, [0,10])
M = dual(lex(dual(N, 12, 4), 12, 8, range(12)), 13, 8)
assert len({M[I+(12,)] * v for I,v in N.items() if v}) == 1
assert all(bool(M[I+(12,)]) == bool(v) for I,v in N.items())

full = (1 << 12) - 1
bases = [mask(I) for I,v in N.items() if v]
rk = [max((A & b).bit_count() for b in bases) for A in range(full + 1)]

# Every cocircuit up to sign is chi(I,-) for an independent 4-tuple I.
vertices, infinity = set(), set()
for I in combinations(range(13), 4):
    row = [chi(M, I+(j,)) for j in range(13)]
    if not any(row):
        continue
    for e in (1,-1):
        if e * row[12] < 0:
            continue
        p = mask(j for j in range(12) if e*row[j] > 0)
        n = mask(j for j in range(12) if e*row[j] < 0)
        (vertices if row[12] else infinity).add((p,n))

# Each feasible face lies above a feasible cocircuit. Its zeros are
# independent, so composition allows every partial filling at that vertex.
zsets = {full ^ (p|n) for p,n in vertices}
assert all(z.bit_count() == rk[z] == 4 for z in zsets)
faces = set()
for p,n in vertices:
    z = full ^ (p|n)
    for a in subs(z):
        for b in subs(z ^ a):
            faces.add((p|a,n|b))

topes = sorted(p for p,n in faces if (p|n) == full)
strata = Counter()
B = []
for P in topes:
    support = 0
    for p,n in infinity:
        if not (p & ~P or n & P):
            support |= p|n
    strata[full ^ support] += 1
    if not support:
        B.append(P)
C = mask([0,9])
print("feasible vertices, feasible topes, bounded topes, C-stratum:",
      len(vertices), len(topes), len(B), strata[C])

# Independently compute the RHS via characteristic-polynomial subset sums.
labels = [str(i) for i in range(1,10)] + ["p'", "u", "v"]
rhs = 1
qint = lambda k: sum(pow(4,i,11) for i in range(k)) % 11
for K in range(full):
    if any(rk[K|b] == rk[K] for b in (1<<i for i in range(12)) if not K&b):
        continue
    if any(rk[K^b] != rk[K] for b in (1<<i for i in range(12)) if K&b):
        continue
    beta = sign(4-rk[K]-1) * sum(sign(A.bit_count())*(4-rk[K|A]) for A in subs(full^K))
    mu = sign(K.bit_count()-rk[K]) * sum(sign(A.bit_count()) for A in subs(K)
                                          if rk[K^A] == (K^A).bit_count())
    assert beta >= 0 and mu >= 0
    k = (full^K).bit_count()
    rhs = rhs * pow(qint(k), beta*mu, 11) % 11
    print("K, stratum, beta, dual_mu, complement_size:",
          [labels[i] for i in range(12) if K>>i&1], strata[K], beta, mu, k)

# Sum (4-1)^dim over common faces. All faces incident to a bounded
# tope are bounded, so no additional boundedness filter is needed.
index = {P:i for i,P in enumerate(B)}
H = np.zeros((len(B),len(B)), dtype=np.int64)
fcounts = Counter()
for p,n in faces:
    z = full ^ (p|n)
    inc = [index[p|a] for a in subs(z) if (p|a) in index]
    if inc:
        dim = 4-z.bit_count()
        fcounts[dim] += 1
        H[np.ix_(inc,inc)] += 3**dim
S = H * np.array([[(-2)**((P^Q).bit_count()) for Q in B] for P in B], dtype=np.int64)
A = S % 11
print("incident bounded face counts by dimension:", sorted(fcounts.items()))
print("matrix SHA256 (row-major residues as bytes, ascending positive masks):",
      sha256(A.astype(np.uint8).tobytes()).hexdigest())

swaps, pivots, det = 0, [], 1
for j in range(len(B)):
    nz = np.flatnonzero(A[j:,j])
    if not len(nz):
        det = 0
        break
    k = j + int(nz[0])
    if k != j:
        A[[j,k]] = A[[k,j]]
        swaps += 1
        det = -det
    a = int(A[j,j])
    pivots.append(a)
    det = det*a % 11
    mult = A[j+1:,j:j+1] * pow(a,-1,11) % 11
    A[j+1:,j:] = (A[j+1:,j:] - mult*A[j,j:]) % 11
print("row swaps, pivot histogram:", swaps, sorted(Counter(pivots).items()))
print("det(S_2) mod 11, formula (2) mod 11, [10]_4 mod 11:", det, rhs, qint(10))
```
