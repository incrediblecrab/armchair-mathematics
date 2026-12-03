```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb, isqrt, prod
import numpy as np
from sympy import nextprime

V = 63
edges = [e for e in combinations(range(6), 2) if e not in {(0, 3), (1, 2), (4, 5)}]
I = (1 << len(edges)) - 1
def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b
def subs(m):
    x = m
    while True:
        yield x
        if not x:
            break
        x = (x - 1) & m
def vm(labels):
    return sum(1 << (int(c) - 1) for c in labels)
def sgn(x):
    return (x > 0) - (x < 0)

def components(m):
    blocks = [1 << i for i in range(6)]
    for bit in bits(m):
        u, v = edges[bit.bit_length() - 1]
        a = next(x for x in blocks if (x >> u) & 1)
        b = next(x for x in blocks if (x >> v) & 1)
        if a != b:
            blocks.remove(a)
            blocks.remove(b)
            blocks.append(a | b)
    return tuple(sorted(blocks))
cc = [components(m) for m in range(I + 1)]
rg = [6 - len(c) for c in cc]
bonds = {s for c in cc if len(c) == 2 for s in c}
w = (1, 4, 4, 1, -5, -5)
ties = {vm(a): 1 for a in ("125", "345")}
ties.update({vm(a): -1 for a in ("135", "245")})
ties.update({V ^ a: -v for a, v in list(ties.items())})
def weight(s):
    return sum(v for i, v in enumerate(w) if (s >> i) & 1)
assert {s for s in bonds if weight(s) == 0} == set(ties)
sig = {s: sgn(weight(s)) or ties[s] for s in bonds}
assert all(sig[V ^ s] == -sig[s] for s in bonds)

# Every corank-two flat contracts to a graph on three connected blocks.
# Realize the prescribed localization on that quotient by a zero-sum vector.
quotients = sorted({c for c in cc if len(c) == 3})
qtypes = Counter()
for blocks in quotients:
    cuts = [(s, [j for j, b in enumerate(blocks) if b & s])
            for s in sorted(bonds) if all((b & s) in (0, b) for b in blocks)]
    found = False
    for a, b in product(range(-2, 3), repeat=2):
        y = (a, b, -a - b)
        if all(sgn(sum(y[j] for j in js)) == sig[s] for s, js in cuts):
            found = True
            break
    assert found, ("invalid localization", blocks, cuts)
    qtypes[len(cuts) // 2] += 1
print("unoriented bonds, corank-two flats, quotient counts by number of bond pairs:",
      len(bonds)//2, len(quotients), dict(sorted(qtypes.items())), flush=True)

cuts4 = list(map(vm, ("125", "345", "135", "245")))
identity = [sum(k * ((s >> i) & 1) for s, k in zip(cuts4, (1, 1, -1, -1)))
            for i in range(6)]
assert identity == [0]*6 and [sig[s] for s in cuts4] == [1, 1, -1, -1]
print("incidence-vector obstruction:", identity, "cut signs:", [sig[s] for s in cuts4])

# In the dual the g-positive cocircuits are signed fundamental circuits T+g.
# Use e_u-e_v for u<v, and normalize the coefficient of g to +.
trees = [m for m in range(I+1) if m.bit_count() == rg[m] == 5]
above = defaultdict(list)
for T in trees:
    plus = 0
    for bit in bits(T):
        u, v = edges[bit.bit_length()-1]
        shore = next(s for s in cc[T ^ bit] if (s >> u) & 1)
        if sig[shore] < 0:
            plus |= bit
    z = I ^ T
    assert z.bit_count() == 7 and rg[I ^ z] == 5
    for freeplus in subs(z):
        above[plus | freeplus].append(z)

# The g-zero cocircuits are the two orientations of each simple graph cycle.
ebit = {e: 1 << i for i, e in enumerate(edges)}
cycles = []
for k in range(3, 7):
    for p in permutations(range(6), k):
        if p[0] != min(p) or p[1] > p[-1]:
            continue
        walk = list(zip(p, p[1:] + p[:1]))
        maskbits = [ebit.get(tuple(sorted(e)), 0) for e in walk]
        if all(maskbits):
            C = sum(maskbits)
            pos = sum(b for b, (u, v) in zip(maskbits, walk) if u < v)
            cycles.extend(((C, pos), (C, C ^ pos)))
B = sorted(P for P in above if not any((P & C) == pos for C, pos in cycles))
print("feasible vertices, unsigned infinity cocircuits, feasible topes, bounded topes:",
      len(trees), len(cycles)//2, len(above), len(B), flush=True)
assert len(B) == 64
r, n = 7, len(B)

# Compute the published exponents independently by characteristic-polynomial
# subset expansion. The direction matroid is the cographic matroid.
rn = [m.bit_count() - 5 + rg[I ^ m] for m in range(I+1)]
exps = Counter()
flat_counts = Counter()
for K in range(I):
    L = I ^ K
    if any(rn[K | b] == rn[K] for b in bits(L)):
        continue
    if any(rn[K ^ b] < rn[K] for b in bits(K)):
        continue
    s = r - rn[K]
    beta = (-1)**(s-1) * sum((-1)**J.bit_count() * (r-rn[K | J]) for J in subs(L))
    mu = (-1)**(K.bit_count()-rn[K]) * sum(
        (-1)**J.bit_count() for J in subs(K) if rn[K ^ J] == (K ^ J).bit_count())
    assert beta >= 0 and mu >= 0
    flat_counts[(L.bit_count(), beta, mu)] += 1
    if beta * mu:
        exps[L.bit_count()] += beta * mu
print("proper cyclic flat counts (complement size, beta, dual mu):", sorted(flat_counts.items()))
print("RHS exponents:", sorted(exps.items()), flush=True)

# Below each bounded P, a face zero set is exactly a subset of a vertex
# zero set below P. Such a face lies below Q iff it contains Sep(P,Q)
# in its zero set. All these faces are bounded.
# Diagonal conjugation by diag((-q)^|P+|) gives polynomial entries
# A[P,Q](t) = t^|Q+ minus P+| h(P intersect Q, t), t=q^2.
A = np.zeros((r+1, n, n), dtype=np.int64)
fcounts = np.zeros((n, n, r+1), dtype=np.int64)
for i, P in enumerate(B):
    Z = sorted({z for vmax in above[P] for z in subs(vmax)})
    masks = np.array(Z, dtype=np.int32)
    dims = np.array([r-z.bit_count() for z in Z])
    for j, Q in enumerate(B):
        sep = P ^ Q
        f = np.bincount(dims[(masks & sep) == sep], minlength=r+1)
        fcounts[i,j] = f
        shift = (Q & ~P).bit_count()
        for d, freq in enumerate(f):
            if freq:
                assert d + sep.bit_count() <= r
                for k in range(d+1):
                    A[shift+k,i,j] += int(freq) * comb(d,k) * (-1)**(d-k)
assert np.array_equal(fcounts, fcounts.transpose(1,0,2))
print("edge order:", [(u+1,v+1) for u,v in edges])
print("first bounded positive mask, its f-vector, ordered pairs sharing a face:",
      B[0], fcounts[0,0].tolist(), int(np.count_nonzero(fcounts.sum(axis=2))))

def rhs(t):
    return prod(sum(t**j for j in range(k))**e for k,e in exps.items())
def exact_det(q):
    t = q*q
    H = [[sum(int(A[d,i,j])*t**d for d in range(r+1)) for j in range(n)] for i in range(n)]
    sign, prev = 1, 1
    for k in range(n-1):
        a = next((i for i in range(k,n) if H[i][k]), None)
        if a is None:
            return 0
        if a != k:
            H[k], H[a] = H[a], H[k]
            sign = -sign
        row = H[k]
        pivot = row[k]
        for i in range(k+1,n):
            v, b = H[i], H[i][k]
            for j in range(k+1,n):
                v[j] = (pivot*v[j]-b*row[j])//prev
        prev = pivot
    return sign*H[-1][-1]

for q in (0,1,2):
    actual, predicted = exact_det(q), rhs(q*q)
    print("q, exact determinant, equality:", q, actual, actual == predicted, flush=True)
    if actual != predicted:
        print("COUNTEREXAMPLE RHS =", predicted)
        raise SystemExit

# Deterministic coefficient certificate: interpolate equality over primes
# until their product exceeds a uniform absolute coefficient bound.
D = max(r*n, sum((k-1)*e for k,e in exps.items()))
norm = np.abs(A).sum(axis=0)
lhs_bound = prod(isqrt(sum(int(a)**2 for a in row)) + 1 for row in norm)
bound = lhs_bound + rhs(1)   # Hadamard on |t|=1, then Cauchy's estimate.
def det_batch(ts,p):
    k = len(ts)
    idx = np.arange(k)
    H = np.zeros((k,n,n), dtype=np.int64)
    for C in A[::-1]:
        H = (H*ts[:,None,None] + C) % p
    det = np.ones(k, dtype=np.int64)
    for j in range(n):
        piv = j + (H[:,j:,j] != 0).argmax(axis=1)
        old = H[:,j,j:].copy()
        H[:,j,j:] = H[idx,piv,j:]
        H[idx,piv,j:] = old
        v = H[:,j,j]
        det = det * np.where(piv == j,v,-v) % p
        if j+1 < n:
            iv = np.array([pow(int(x),-1,p) if x else 0 for x in v], dtype=np.int64)
            mul = H[:,j+1:,j]*iv[:,None] % p
            block = H[:,j+1:,j+1:]
            block[:] = (block - mul[:,:,None]*H[:,None,j,j+1:]) % p
    return det
Pprod, primes, p = 1, [], 10**9
while Pprod <= bound:
    p = int(nextprime(p))
    assert p > D**2 and p*p < 2**63
    for lo in range(0,D+1,64):
        qs = list(range(lo,min(lo+64,D+1)))
        ts = np.array([q*q for q in qs], dtype=np.int64)
        ds = det_batch(ts,p)
        for q, residue in zip(qs,ds):
            t = q*q
            pred = prod(pow(sum(pow(t,j,p) for j in range(k)) % p,e,p)
                        for k,e in exps.items()) % p
            if int(residue) != pred:
                print("COUNTEREXAMPLE q, prime, LHS and RHS residues:", q,p,int(residue),pred)
                print("exact LHS, RHS:",exact_det(q),rhs(t),flush=True)
                raise SystemExit
    Pprod *= p
    primes.append(p)
print("POLYNOMIAL EQUALITY CERTIFIED; t-degree bound, square nodes per prime:", D,D+1)
print("consecutive primes above 10^9: count, first, last:",len(primes),primes[0],primes[-1])
print("absolute difference coefficient bound, prime product:",bound,Pprod,flush=True)
```
