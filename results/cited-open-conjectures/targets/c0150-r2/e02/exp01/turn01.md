```python
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import factorial
from operator import mul
import numpy as np

P, N, EXPECTED = 998244353, 20, 823065

def modprod(xs):
    a = 1
    for x in xs:
        a = a * int(x) % P
    return a

inv, D = {}, {}
for q in (3, 9):
    den = [(1 - pow(q, k, P)) % P for k in range(1, N + 1)]
    assert all(den)
    D[q] = modprod(den)
    inv[q] = (0,) + tuple(pow(x, -1, P) for x in den)
    print("q, invertible factors, D20 mod p:", q, len(den), D[q])

def conv(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % P for x in c)

def dot(a, b):
    assert len(a) == len(b)
    return sum(map(mul, a, b)) % P

# f stores coefficients of F_T(z)/z. For root color c, F_T(q^c)
# is its coloring series; the sum over c sends z^k to 1/(1-q^k).
@cache
def message(t, q):
    f = (1,)
    for child in t:
        _, h = message(child, q)
        f = conv(f, h)
    s = dot(f, inv[q][1:len(f)+1])
    return f, (s,) + tuple((-v) % P for v in f)

size, word, tree = [], [], []

def forests(weight, hi):
    if weight == 0:
        yield ()
        return
    hi = min(hi, bisect_right(size, weight) - 1)
    for a in range(hi, -1, -1):
        for tail in forests(weight - size[a], a):
            yield (a,) + tail

def concatenate(ids):
    w = 0
    for a in ids:
        w = (w << (2*size[a])) | word[a]
    return w

# Rooted word: 1, child words in decreasing numeric order, 0.
for n in range(1, 11):
    layer = sorted((((1 << (2*(n-1))) | concatenate(ids)) << 1, ids)
                   for ids in forests(n-1, len(size)-1))
    for w, ids in layer:
        size.append(n)
        word.append(w)
        tree.append(tuple(tree[a] for a in ids))

F, H = zip(*(message(t, 3) for t in tree))
def ids_of_size(s):
    return range(bisect_left(size, s), bisect_right(size, s))

def enumerate20():
    # A unique centroid has only limbs of size < 10. Separate its
    # largest limb a, precomputing L(z^(j+1) H_a) for the final dot.
    for s in range(1, 10):
        ids = ids_of_size(s)
        rem = 19 - s
        kernels = {
            a: tuple(dot(H[a], inv[3][j+1:j+s+2]) for j in range(rem+1))
            for a in ids
        }
        for rest in forests(rem, ids.stop-1):
            tail = concatenate(rest)
            poly = (1,)
            for b in rest:
                poly = conv(poly, H[b])
            for a in range(max(ids.start, rest[0]), ids.stop):
                head = (1 << (2*s)) | word[a]
                w = ((head << (2*rem)) | tail) << 1
                yield w, dot(poly, kernels[a])

    # Two centroids: join any unordered pair of rooted 10-vertex halves.
    # Subtract L(F_a F_b), exactly the equal-endpoint-color contribution.
    ids = ids_of_size(10)
    for a in ids:
        kernel = tuple(dot(F[a], inv[3][j+1:j+11]) for j in range(1, 11))
        for b in range(ids.start, a+1):
            w = (word[a] << 20) | word[b]
            yield w, (H[a][0]*H[b][0] - dot(kernel, F[b])) % P

rows = np.fromiter(enumerate20(), dtype=[("word", "<u8"), ("r3", "<u4")])
distinct_words = np.unique(rows["word"]).size
print("enumerated, distinct centroid encodings:", len(rows), distinct_words)
assert len(rows) == distinct_words == EXPECTED

def decode(w):
    roots, stack = [], []
    for bit in format(w, "040b"):
        if bit == "1":
            stack.append([])
        else:
            t = tuple(stack.pop())
            (stack[-1] if stack else roots).append(t)
    assert not stack and len(roots) in (1, 2)
    return roots[0] if len(roots) == 1 else roots[0] + (roots[1],)

order = np.argsort(rows["r3"])
r3 = rows["r3"][order]
bounds = np.r_[0, np.flatnonzero(r3[1:] != r3[:-1]) + 1, len(rows)]
counts = np.diff(bounds)
print("q=3 distinct residues:", len(counts))
print("q=3 bucket size -> number of buckets:", dict(sorted(Counter(map(int, counts)).items())))
print("q=3 product of successive distinct residue gaps mod p:",
      modprod(np.diff(r3[bounds[:-1]].astype(np.int64))))

survivors = []
tested = 0
gap9 = 1
for i in np.flatnonzero(counts > 1):
    by9 = defaultdict(list)
    values = []
    for j in order[bounds[i]:bounds[i+1]]:
        w = int(rows["word"][j])
        t = decode(w)
        assert message(t, 3)[1][0] == int(rows["r3"][j])
        v = message(t, 9)[1][0]
        by9[v].append(w)
        values.append(v)
    for a, b in combinations(values, 2):
        tested += 1
        gap9 = gap9 * (a-b)**2 % P
    survivors.extend(g for g in by9.values() if len(g) > 1)

print("q=9 pairs tested, product of squared within-bucket differences mod p:", tested, gap9)
print("distinct residue pairs:", EXPECTED - sum(len(g)-1 for g in survivors))
print("pairs requiring integer numerator comparison:", sum(len(g)*(len(g)-1)//2 for g in survivors))

# Inclusion-exclusion fallback: count edge subsets by the size of the
# root component and the sorted sizes of all other components.
@cache
def component_counts(t):
    states = {(1, ()): 1}
    for child in t:
        new = Counter()
        for (a, A), m in states.items():
            for (b, B), n in component_counts(child).items():
                other = tuple(sorted(A+B))
                new[a+b, other] += m*n
                new[a, tuple(sorted(other+(b,)))] += m*n
        states = new
    return states

def numerator(w):
    parts = Counter()
    for (a, A), m in component_counts(decode(w)).items():
        parts[tuple(sorted(A+(a,)))] += m
    assert sum(parts.values()) == 2**19
    coeff = [0]*191
    for part, m in parts.items():
        g = [1] + [0]*190
        for k in part:
            for j in range(k, 191):
                g[j] += g[j-k]
        sign = (-1)**(20-len(part))
        for j, x in enumerate(g):
            coeff[j] += sign*m*x
    for k in range(1, 21):
        for j in range(190, k-1, -1):
            coeff[j] -= coeff[j-k]
    assert sum(coeff) == factorial(20)
    for q in (3, 9):
        assert sum(x*pow(q, j, P) for j, x in enumerate(coeff)) % P == D[q]*message(decode(w), q)[1][0] % P
    return tuple(coeff)

classes = EXPECTED
for group in survivors:
    exact = defaultdict(list)
    for w in group:
        exact[numerator(w)].append(w)
    classes -= len(group) - len(exact)
    for coeff, words in exact.items():
        if len(words) > 1:
            print("COUNTEREXAMPLE: distinct canonical centroid words:",
                  [format(w, "040b") for w in words])
            print("common D20*ps numerator, coefficients q^0 through q^190:", coeff)
print("exact distinct stable principal specializations:", classes, "of", EXPECTED)
```
