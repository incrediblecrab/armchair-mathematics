```python
from itertools import combinations, product
from functools import lru_cache
import numpy as np
from sympy import isprime, primitive_root

seed = "-++++++++++++--------+--++++++++++--------+++++++---++--++++++++-------------------+"
assert len(seed) == 84
R = dict(zip(combinations(range(9), 3), (1 if v == "+" else -1 for v in seed)))
g, a, b, c = 0, 9, 10, 11
full = (1 << 12) - 1
finite = full ^ 1

def mask(I):
    return sum(1 << x for x in I)

def subs(s):
    v = s
    while True:
        yield v
        if not v:
            break
        v = (v - 1) & s

def bracket(tab, J, x):
    if x in J:
        return 0
    return (-1)**sum(j > x for j in J) * tab[tuple(sorted((*J, x)))]

base = {I: R[I[:3]] if I[-1] == a else 0 for I in combinations(range(10), 4)}

def order(n, shift):
    return tuple(range(shift, n)) + tuple(range(shift))

def extension(tab, n, shift):
    out = tab.copy()
    for J in combinations(range(n), 3):
        out[J + (n,)] = next((v for x in order(n,shift) if (v := bracket(tab,J,x))), 0)
    return out

@lru_cache(None)
def rank_table(bases):
    indep = {s for B in bases for s in subs(B)}
    rank = [0] * (1 << 12)
    for s in range(1, 1 << 12):
        if s in indep:
            rank[s] = s.bit_count()
        else:
            rank[s] = max(rank[s ^ (1 << i)] for i in range(12) if s >> i & 1)
    return rank

def rhs_data(rank):
    def rk(s):
        return rank[s | 1] - 1
    def characteristic(S, f):
        h = [0] * (f(S) + 1)
        for A in subs(S):
            h[f(S) - f(A)] += (-1)**A.bit_count()
        return h
    cyclic = []
    for K in subs(finite):
        if K == finite:
            continue
        if any(rk(K | (1 << i)) == rk(K) for i in range(1,12) if not K >> i & 1):
            continue
        if any(rk(K ^ (1 << i)) < rk(K) for i in range(1,12) if K >> i & 1):
            continue
        h = characteristic(finite ^ K, lambda A: rk(A | K) - rk(K))
        hd = characteristic(K, lambda A: A.bit_count() + rk(K ^ A) - rk(K))
        beta = (-1)**(len(h)-2) * sum(i*v for i,v in enumerate(h))
        mu = (-1)**(len(hd)-1) * hd[0]
        cyclic.append((tuple(i for i in range(1,12) if K >> i & 1), h, hd, beta, mu))
    return sorted(cyclic)

def chamber_data(tab, rank):
    coc = set()
    for J in combinations(range(12), 3):
        vals = [bracket(tab, J, x) for x in range(12)]
        pos = mask(i for i,v in enumerate(vals) if v > 0)
        neg = mask(i for i,v in enumerate(vals) if v < 0)
        if pos | neg:
            z = full ^ (pos | neg)
            assert rank[z] == 3
            coc.update(((pos, z), (neg, z)))
    at_inf = [(p,z) for p,z in coc if z & 1]
    vertices = [(p,z) for p,z in coc if p & 1]
    faces = set()
    for p,z in vertices:
        assert rank[z] == z.bit_count()
        # Every feasible face contains a feasible vertex. Independence at the
        # vertex makes every local filling by 0,+,- an actual covector.
        for w in subs(z):
            for extra_pos in subs(z ^ w):
                faces.add((p | extra_pos, w))
    assert all(rank[z] == z.bit_count() for _,z in faces)
    topes = sorted(p for p,z in faces if not z)
    B = [t for t in topes if not any((t & (full ^ z)) == p for p,z in at_inf)]
    ids = {t:i for i,t in enumerate(B)}
    C = np.zeros((4,len(B),len(B)), dtype=np.int64)
    for p,z in faces:
        incident = [ids[t] for s in subs(z) if (t := p | s) in ids]
        for i in incident:
            for j in incident:
                C[3-rank[z],i,j] += 1
    dist = np.array([[(t ^ u).bit_count() for u in B] for t in B], dtype=np.int64)
    for k in range(4):
        assert np.all(dist[C[k] != 0] + 2*k <= 6)
    counts = tuple(sum(3-rank[z] == k for _,z in faces) for k in range(4))
    return C, dist, counts, len(B), len(at_inf)

def bareiss(A):
    A = A.tolist()
    n = len(A)
    prev = sign = 1
    for k in range(n-1):
        j = next((j for j in range(k,n) if A[j][k]), None)
        if j is None:
            return 0
        if j != k:
            A[k],A[j] = A[j],A[k]
            sign = -sign
        row = A[k]
        v = row[k]
        for i in range(k+1,n):
            u, ri = A[i][k], A[i]
            for j in range(k+1,n):
                ri[j] = (v*ri[j] - u*row[j]) // prev
        prev = v
    return sign*A[-1][-1]

def valuation(n,p):
    if not n:
        return "infinite"
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e

target = ((4**11-1)//3)**15 * 21**21
print("Seed:", seed, "g,a,b,c =", (g,a,b,c))
for n in (b,c):
    print("Positive lists for", n, [order(n,s) for s in range(4)])
print("Predicted integer:", target)
all_data = {}
results = set()
first_bases = None
for s,t in product(range(4), repeat=2):
    tab = extension(extension(base, b, s), c, t)
    bases = frozenset(mask(I) for I,v in tab.items() if v)
    rank = rank_table(bases)
    if first_bases is None:
        first_bases = bases
        print("Proper cyclic flats: (labels, chi contraction ascending, chi dual restriction ascending, beta, mu)")
        print(rhs_data(rank))
    assert bases == first_bases
    C,dist,fvec,nB,nInf = chamber_data(tab, rank)
    S = sum(3**k*C[k] for k in range(4)) * ((-2)**dist)
    det = bareiss(S)
    results.add(det)
    print("shifts", (s,t), "affine f-vector", fvec, "bounded", nB,
          "infinity cocircuits", nInf, "trace", int(S.trace()),
          "v7", valuation(det,7), "matches", det == target, flush=True)
    if det != target:
        print("MISMATCH: actual full integer", det, flush=True)
    all_data[s,t] = C,dist
print("Distinct exact determinants:", sorted(results), flush=True)

# For these same lifts, try to certify the entire polynomial by proving
# corank at least 15 and 21 at primitive 11th and 3rd roots of q, respectively.
def mod_rank(A,p):
    A = A.copy()
    r,n = 0,len(A)
    for j in range(n):
        nz = np.flatnonzero(A[r:,j])
        if not len(nz):
            continue
        k = r + int(nz[0])
        if r != k:
            A[[r,k]] = A[[k,r]]
        u = pow(int(A[r,j]), -1, p)
        factors = (A[r+1:,j] * u) % p
        A[r+1:,j+1:] = (A[r+1:,j+1:] - factors[:,None]*A[r,j+1:]) % p
        r += 1
    return r

@lru_cache(None)
def prime_data(k):
    lo = 2**28 if k == 0 else prime_data(k-1)[0] + 1
    p = ((lo-1 + 65)//66)*66 + 1
    while not isprime(p):
        p += 66
    gen = int(primitive_root(p))
    roots = {m: [pow(gen, ((p-1)//m)*i, p) for i in range(1,m)] for m in (11,3)}
    assert p < 2**30
    return p,roots

def certify_polynomial(C,dist):
    n = dist.shape[0]
    B = int(sum(2**k*C[k] for k in range(4)).sum(axis=1).max())
    need = {11:15, 3:21}
    # Each k-minor has coefficient l1 norm <= B**k by the determinant
    # expansion. Its remainder modulo Phi_m (m prime) has coefficients
    # bounded by the same number: fold modulo q**m-1, then subtract
    # the coefficient at m-1 from each of the other coefficients.
    bound = max(B**(n-e+1) for e in need.values())
    primes = 0
    modulus = 1
    minnull = {m:n for m in need}
    while modulus <= 2*bound:
        p,roots = prime_data(primes)
        for m,e in need.items():
            for q in roots[m]:
                w = np.array([pow(q*q-1,k,p) for k in range(4)], dtype=np.int64)
                H = (w @ C.reshape(4,-1)).reshape(n,n) % p
                power = np.array([pow(-q,k,p) for k in range(12)], dtype=np.int64)
                null = n - mod_rank(H * power[dist] % p,p)
                minnull[m] = min(minnull[m],null)
                if null < e:
                    return False,B,primes,(m,p,q,null)
        modulus *= p
        primes += 1
    # All coefficients of every forbidden-size minor's remainder are
    # divisible by modulus, hence zero. Rational cyclotomic corank e
    # implies multiplicity >= e in det. Tope parity gives the factors
    # at -q as well. Their combined degree is 384, the determinant bound;
    # the already computed integer at q=2 then fixes the constant.
    assert 2*sum((m-1)*e for m,e in need.items()) == 6*n
    return True,B,primes,minnull

if results == {target}:
    for shifts,(C,dist) in all_data.items():
        cert = certify_polynomial(C,dist)
        print("polynomial certificate (success,row bound,prime count,minimum nullities)", shifts, cert, flush=True)
```
