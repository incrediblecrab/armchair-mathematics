```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial, gcd, isqrt, lcm, prod
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form

n, modulus = 64, 2016
fac = [factorial(i) for i in range(n + 1)]

# Deduplicate cycle types, preferring the pure description when a = 2.
spec = {}
for fused in (0, 1):
    for b in range(3):
        for k in range(2, n - b + 1):
            a, rem = divmod(n - b, k)
            if rem == 0 and a >= 2 * fused:
                D = (2*k,)*fused + (k,)*(a-2*fused) + (1,)*b
                spec.setdefault(D, (b, k, fused))
classes = sorted(spec, key=spec.get)
m = len(classes)
sizes = [fac[n] // prod(i**v * fac[v] for i, v in Counter(D).items())
         for D in classes]

def subsets(d, lo, budget, xs=(), total=0, content=0):
    if not d:
        yield (total, content), xs
        return
    hi = (budget - d*(d-1)//2) // d
    for x in range(lo, hi + 1):
        yield from subsets(d-1, x+1, budget-x, xs+(x,), total+x,
                           content+x*(x+1)//2)

def zero_shapes():
    # Frobenius arms and legs: equal triangular sums mean zero content.
    for d in range(1, isqrt(n) + 1):
        groups = defaultdict(list)
        for key, xs in subsets(d, 0, n-d-d*(d-1)//2):
            groups[key].append(xs)
        for (s, t), arms in groups.items():
            for A in arms:
                for B in groups.get((n-d-s, t), ()):
                    L = B[-1] + 1
                    beta = (1 << L) - 1
                    for a, b in zip(A, B):
                        beta ^= (1 << (L+a)) | (1 << (L-1-b))
                    yield A, B, beta

@lru_cache(maxsize=32768)
def hooks(beta, h):
    targets = (beta >> h) & ~beta
    out = []
    while targets:
        dst = targets & -targets
        targets -= dst
        src = dst << h
        sign = (-1)**((beta & (src-dst)).bit_count() % 2)
        new = beta ^ src ^ dst
        # Delete trailing zero rows of the partition.
        low = (new+1) & -(new+1)
        out.append((new >> (low.bit_length()-1), sign))
    return tuple(out)

@lru_cache(maxsize=100000)
def equal_cycles(beta, k):
    if not beta:
        return 1
    if beta.bit_length() <= k:
        return 0
    L = beta.bit_count()
    runners = defaultdict(list)
    seen = weight = crossings = 0
    while beta:
        bead = beta & -beta
        beta -= bead
        q, r = divmod(bead.bit_length()-1, k)
        j = len(runners[r])
        end = r + k*j
        if end >= L:  # Packed runners do not give the empty core.
            return 0
        crossings += (seen >> (end+1)).bit_count()
        seen |= 1 << end
        weight += q-j
        runners[r].append(q)
    # Quotient hook formula in beta numbers on each runner.
    num, den = fac[weight], 1
    for rail in runners.values():
        if rail[-1] == len(rail)-1:
            continue
        for j, q in enumerate(rail):
            den *= fac[q]
            num *= prod(q-v for v in rail[:j])
    value, rem = divmod(num, den)
    assert rem == 0
    return -value if crossings % 2 else value

@lru_cache(maxsize=65536)
def after_ones(beta, k, fused):
    if not fused:
        return equal_cycles(beta, k)
    return sum(s * equal_cycles(mu, k) for mu, s in hooks(beta, 2*k))

def character_row(beta):
    branches = [{beta: 1}]
    for _ in range(2):
        nxt = Counter()
        for mu, mult in branches[-1].items():
            for nu, sign in hooks(mu, 1):
                nxt[nu] += mult * sign
        branches.append(nxt)
    return tuple(sum(mult * after_ones(mu, k, f)
                     for mu, mult in branches[b].items())
                 for b, k, f in map(spec.get, classes))

rows = {(A, B): character_row(beta) for A, B, beta in zero_shapes()}
signs = [(-1)**((n-len(D)) % 2) for D in classes]
assert all(rows[B, A] == tuple(s*v for s, v in zip(signs, row))
           for (A, B), row in rows.items())
distinct = sorted(set(rows.values()))
print("content-zero partitions:", len(rows), "classes:", m,
      "distinct character rows:", len(distinct), flush=True)

# Rational row reduction before column weighting keeps intermediate integers small.
R, piv = Matrix(distinct).rref()
rank = len(piv)
eqs = []
for i in range(rank):
    row = [R[i, j] * sizes[j] for j in range(m)]
    den = lcm(*(int(x.q) for x in row))
    vals = [int(x*den) for x in row]
    g = gcd(*vals)
    eqs.append([x//g for x in vals])
E = Matrix(eqs)

# Column HNF of [I; E] retains the unimodular change of coordinates in
# its top block. Its first m-rank columns are the saturated integer kernel.
H = hermite_normal_form(eye(m).col_join(E))
U = H[:m, :]
nullity = m-rank
K = U[:, :nullity]
assert abs(U.det()) == 1 and H[m:, :] == E*U
assert E*K == Matrix.zeros(rank, nullity)

print("rank:", rank, "integer kernel rank:", nullity)
print("columns (index, fixed points, k, fused):",
      [(j, *spec[D]) for j, D in enumerate(classes)])
totals = []
for j in range(nullity):
    u = [int(x) for x in K[:, j]]
    weighted = [(i, u[i]*sizes[i]) for i in range(m) if u[i]]
    assert all(sum(v*row[i] for i, v in weighted) == 0 for row in distinct)
    total = sum(v for i, v in weighted)
    totals.append(total)
    print("basis", j, [(i, u[i]) for i, _ in weighted],
          "augmentation mod 2016:", total % modulus)
print("gcd of all kernel augmentations:", gcd(*totals))
print("all integer vectors pass:", all(v % modulus == 0 for v in totals))

square = rows[(tuple(range(8)), tuple(range(8)))]
def valuation(x, p):
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e

Bidx = classes.index((4,) + (2,)*29 + (1,)*2)
print("square character on (4,2^29,1^2):", square[Bidx])
for p in (2, 3, 7):
    i = classes.index((p,)*(n//p) + (1,)*(n%p))
    print("p, square chi(Dp), v_p(|Dp|chi), min other class size valuation,"
          " min other nonzero square-row term valuation:",
          p, square[i], valuation(sizes[i]*square[i], p),
          min(valuation(s, p) for j, s in enumerate(sizes) if j != i),
          min(valuation(s*c, p) for j, (s, c) in enumerate(zip(sizes, square))
              if j != i and c))
```
