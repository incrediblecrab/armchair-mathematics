```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial, prod
import networkx as nx

p = 998244353

# State 0 is the closed forest sum. State k>0 leaves the root
# component of size k unweighted until its edge to its parent is cut.
def evaluator(weights, modulus=None):
    cap = len(weights) - 1

    @cache
    def dp(tree):
        a = [0, 1]
        for branch in tree:
            b = dp(branch)
            top = min(cap, len(a) + len(b) - 2)
            out = [0] * (top + 1)
            for i in range(1, len(a)):
                out[i] += a[i] * b[0]
                for j in range(1, min(len(b) - 1, top - i) + 1):
                    out[i+j] += a[i] * b[j]
            a = out if modulus is None else [x % modulus for x in out]
        closed = sum(weights[i] * a[i] for i in range(1, len(a)))
        a[0] = closed if modulus is None else closed % modulus
        return tuple(a)

    return dp

# (-1)^(j-1) p_j / p_1^j = (q-1)^j / (q^j-1).
def modular_weights(q, cap):
    return [0] + [pow(q-1, j, p) * pow((pow(q, j, p)-1) % p, -1, p) % p
                  for j in range(1, cap+1)]

sieves = [evaluator(modular_weights(q, cap), p)
          for cap in (4, 32) for q in (3, 243)]

cores = []
for g in nx.nonisomorphic_trees(10):
    if max(dict(g.degree()).values()) <= 4:
        cores.append((tuple(tuple(sorted(g[i])) for i in range(10)),
                      tuple(nx.center(g))))
assert len(cores) == 75

def tree_code(ci, mask):
    adj, centers = cores[ci]
    def rooted(i, parent):
        leaves = 3 + ((mask >> i) & 1) - len(adj[i])
        assert leaves >= 0
        return ((),) * leaves + tuple(sorted(rooted(j, i) for j in adj[i] if j != parent))
    # Stripping all leaves once recovers the core, so its center set is invariant.
    return min(rooted(i, -1) for i in centers)

def describe(row):
    n, ci, mask = row[:3]
    adj = cores[ci][0]
    return dict(n=n, core_edges=[(i,j) for i in range(10) for j in adj[i] if i<j],
                degree_four=[i for i in range(10) if mask >> i & 1])

rows = []
raw = 0
for ci, (adj, centers) in enumerate(cores):
    forced = sum(1 << i for i in range(10) if len(adj[i]) == 4)
    seen = set()
    for mask in range(1, 1024):
        if mask & forced != forced:
            continue
        raw += 1
        tree = tree_code(ci, mask)
        if tree not in seen:
            seen.add(tree)
            rows.append((22 + mask.bit_count(), ci, mask, *(f(tree)[0] for f in sieves)))
    for f in sieves:
        f.cache_clear()

orders = Counter(r[0] for r in rows)
print("cores, feasible assignments, nonisomorphic trees:", len(cores), raw, len(rows))
print("trees by order:", sorted(orders.items()))
print("same-order unordered pairs:", sum(comb(k, 2) for k in orders.values()))

def screen(label, col):
    buckets = defaultdict(list)
    for r in rows:
        buckets[r[0], r[col]].append(r)
    ties3 = 0
    survivors = []
    delta = 1
    for group in buckets.values():
        for a, b in combinations(group, 2):
            ties3 += 1
            d = (a[col+1] - b[col+1]) % p
            if d:
                delta = delta * d*d % p
            else:
                survivors.append((a,b))
    print(label, "distinct (order,q=3) keys:", len(buckets),
          "tied pairs at 3:", ties3, "tied pairs at both:", len(survivors),
          "product of squared nonzero second-point differences:", delta)
    return survivors

partial = screen("size <= 4", 3)
full = screen("all sizes, normalized stable specialization", 5)

# Exact coefficient packing for the unsigned forest counts. Each count
# is <= 2^31, and b<=16, c<=10 make b+17*c+187*d injective.
digit = (1 << 32) - 1
packed = evaluator([0, 1, 1 << 32, 1 << (32*17), 1 << (32*187)])
classes = Counter()
for a,b in partial:
    n = a[0]
    x, y = (packed(tree_code(r[1], r[2]))[0] for r in (a,b))
    formal, specialized = Counter(), Counter()
    M, K = n//3, n//4
    if x == y:
        kind = "identical before either substitution"
    else:
        for d in range(K+1):
            for c in range((n-4*d)//3+1):
                for h in range((n-4*d-3*c)//2+1):
                    shift = 32*(h+17*c+187*d)
                    z = ((x >> shift) & digit) - ((y >> shift) & digit)
                    if z:
                        z *= (-1)**(h+d) * 4**c
                        for j in range(M-c+1):
                            formal[h+2*c+2*j,d] += z * comb(M-c,j) * 3**(M-c-j)
        for (e,d), z in formal.items():
            if z:
                for j in range(K-d+1):
                    specialized[e+3*d+2*j] += z * 2**d * comb(K-d,j)
        if any(specialized.values()):
            kind = "modular coincidence only"
        elif any(formal.values()):
            kind = "genuinely requires the four-vertex identity"
            if not classes[kind]:
                print("partial witness:", describe(a), describe(b))
                print("coefficients (t exponent,v exponent) of (3+t^2)^M times difference:",
                      sorted((k,v) for k,v in formal.items() if v))
                print("full normalized residues at 3,243:", a[5:], b[5:])
        else:
            kind = "three-vertex substitution already suffices"
    classes[kind] += 1
print("exact classification of partial survivors:", dict(classes))

# D_n S_T has nonnegative integer coefficients by the P-partition
# expansion, with sum n! (the empty edge set gives the leading pole).
# Thus one integer evaluation at a power of two greater than n!
# encodes every coefficient without carries.
for a,b in full:
    n = a[0]
    bits = factorial(n).bit_length()
    Q = 1 << bits
    exact = evaluator([0] + [Fraction((Q-1)**j, Q**j-1) for j in range(1,n+1)])
    scale = prod((Q**j-1)//(Q-1) for j in range(1,n+1))
    polys = []
    for r in (a,b):
        value = exact(tree_code(r[1],r[2]))[0] * scale
        assert value.denominator == 1
        v = value.numerator
        coeff = [(v >> (bits*i)) & (Q-1) for i in range(comb(n,2)+1)]
        assert v >> (bits*len(coeff)) == 0 and sum(coeff) == factorial(n)
        polys.append(coeff)
    exact.cache_clear()
    if polys[0] == polys[1]:
        print("CERTIFIED COUNTEREXAMPLE:", describe(a), describe(b))
        print("common D_n S_T numerator, low degree first:", polys[0])
    else:
        i = next(i for i,(u,v) in enumerate(zip(*polys)) if u != v)
        print("full modular tie separated:", describe(a), describe(b),
              "first differing numerator coefficient:", i, polys[0][i], polys[1][i])
```
