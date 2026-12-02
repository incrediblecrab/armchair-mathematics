```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import factorial
from hashlib import sha256
import sympy as sp

def partitions(total, least=1):
    if total == 0:
        yield ()
    for a in range(least, total + 1):
        for rest in partitions(total - a, a):
            yield (a,) + rest

@cache
def edge_profile(parents):
    # Signed component-size multiplicities from the full edge inclusion-exclusion.
    n = len(parents)
    sizes = [1] * n
    closed = []
    counts = Counter()

    def visit(v, sign):
        if not v:
            counts[tuple(sorted((*closed, sizes[0])))] += sign
            return
        closed.append(sizes[v])
        visit(v - 1, sign)
        closed.pop()
        p = parents[v]
        sizes[p] += sizes[v]
        visit(v - 1, -sign)
        sizes[p] -= sizes[v]

    visit(n - 1, 1)
    return counts

@cache
def spider_profile(arms):
    parents = [0]
    for a in arms:
        p = 0
        for _ in range(a):
            parents.append(p)
            p = len(parents) - 1
    return edge_profile(tuple(parents))

@cache
def pole_profile(arms, r):
    # n < 2r, so removing the single part r gives the coefficient of p_r.
    result = {}
    for parts, c in spider_profile(arms).items():
        if r in parts:
            i = parts.index(r)
            result[parts[:i] + parts[i+1:]] = c
    return result

by_k = Counter()
by_n = Counter()
for n in range(4, 16):
    groups = defaultdict(list)
    for a in partitions(n - 1):
        if len(a) >= 3:
            groups[len(a)].append(a)
    for group in groups.values():
        for a, b in combinations(group, 2):
            ell = min(x for x in set(a + b) if a.count(x) != b.count(x))
            k = ell + 1
            r = n - k
            assert r > max(k, *a, *b), (a, b, k, r)
            delta = sum(x >= k for x in a) - sum(x >= k for x in b)
            assert delta
            A, B = pole_profile(a, r), pole_profile(b, r)
            path = edge_profile((0,) + tuple(range(k - 1)))
            sign = (-1)**(r - 1)
            for s in A.keys() | B.keys() | path.keys():
                assert A.get(s, 0) - B.get(s, 0) == sign * delta * path.get(s, 0), (a, b, s)
            by_k[k] += 1
            by_n[n] += 1

print("Exact residue identities:", sum(by_k.values()), "by k:", sorted(by_k.items()),
      "by order:", sorted(by_n.items()), flush=True)
a, b = (1, 1, 3), (1, 2, 2)
print("Order-six example, signed p_4 coefficients:", a, pole_profile(a, 4),
      b, pole_profile(b, 4), flush=True)

K = 64
dmax = K * (K - 1) // 2
W = dmax + 4
F = [[1] + [0] * W]
N = [(1,)]
digest = sha256()
for k in range(1, K + 1):
    row = [0] * (W + 1)
    for j in range(1, k + 1):
        term = F[k - j].copy()
        for i in range(j, W + 1):
            term[i] += term[i - j]
        if j % 2:
            row = [a + b for a, b in zip(row, term)]
        else:
            row = [a - b for a, b in zip(row, term)]
    F.append(row)
    # D_k F_k has degree <= d: every denominator in edge IE divides D_k
    # and has degree k. Four extra coefficients provide a truncation check.
    d = k * (k - 1) // 2
    num = row[:d + 5]
    for j in range(1, k + 1):
        for i in range(len(num) - 1, j - 1, -1):
            num[i] -= num[i - j]
    assert not any(num[d + 1:]) and sum(num) == factorial(k)
    num = num[:d + 1]
    N.append(tuple(num))
    digest.update((",".join(map(str, num)) + "\n").encode())
print("N_1 through N_64 SHA256 (ascending coefficients, padded through binom(k,2)):",
      digest.hexdigest(), flush=True)

# If phi(r) <= 2016, r has at most five distinct primes:
# six would give phi(r) >= 1*2*4*6*10*12 = 5760.
# Hence r/phi(r) <= (2*3*5*7*11)/(1*2*4*6*10) = 2310/480.
R = dmax * 2310 // 480
phi = list(range(R + 1))
phi_at_2 = [0] + [(1 << r) - 1 for r in range(1, R + 1)]
for r in range(1, R + 1):
    if r > 1 and phi[r] == r:
        for m in range(r, R + 1, r):
            phi[m] -= phi[m] // r
    for m in range(2 * r, R + 1, r):
        phi_at_2[m] //= phi_at_2[r]

x = sp.Symbol("q")
@cache
def cyclo(r):
    return tuple(map(int, reversed(sp.cyclotomic_poly(r, x, polys=True).all_coeffs())))

def exact_quotient_if_divisible(a, b):
    a = list(a)
    d = len(b) - 1
    quotient = [0] * (len(a) - d)
    for i in range(len(a) - 1, d - 1, -1):
        c = quotient[i - d] = a[i]
        if c:
            for j in range(d + 1):
                a[i - d + j] -= c * b[j]
    return quotient if not any(a[:d]) else None

eligible = integer_hits = 0
hits = []
for k in range(1, K + 1):
    num = N[k]
    at2 = 0
    for c in reversed(num):
        at2 = 2 * at2 + c
    for r in range(k + 1, R + 1):
        if phi[r] > len(num) - 1:
            continue
        eligible += 1
        if at2 % phi_at_2[r]:
            continue
        integer_hits += 1
        b = cyclo(r)
        t, a = 0, num
        while len(a) >= len(b):
            q = exact_quotient_if_divisible(a, b)
            if q is None:
                break
            a = q
            t += 1
        if t:
            hits.append((k, r, t))
print("Exhaustive r bound:", R, "degree-eligible (k,r):", eligible,
      "passed necessary integer test at 2:", integer_hits)
print("All (k,r,multiplicity) with r>k:", hits)
```
