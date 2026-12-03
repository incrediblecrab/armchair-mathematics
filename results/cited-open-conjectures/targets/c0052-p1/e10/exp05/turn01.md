```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, gcd

@lru_cache(maxsize=32768)
def column(r, a, b):
    v = a + r - b
    if b < 0 or v < 0 or v % 2:
        return 0, 0
    h = v // 2
    A = comb(b + h, h)
    B = A * h // (b + h) if h else 0
    return A, B  # diagonal A, off-diagonal -B

def transition(r, a, b):
    A, U = column(r, a[0], b[0])
    B, V = column(r, a[1], b[1])
    C, W = column(r, a[2], b[2])
    return (A*B - U*V)*C - (A*V + U*B + 2*U*V)*W

def insert(f, r):
    out = Counter()
    for a, weight in f.items():
        for h in range(r + 1):
            for k in range(r - h + 1):
                b = (a[0]+r-2*h, a[1]+r-2*k, a[2]-r+2*(h+k))
                v = transition(r, a, b)
                assert v >= 0
                if v:
                    out[b] += weight*v
    p = sum(next(iter(f))) - 1
    assert sum(out.values())*(p+r+1) == sum(f.values())*(p+1)*comb(p+2*r, r)
    return out

orders = list(permutations((1, 4, 7)))
branches = insert({(1, 0, 0): 1}, 2)
assert branches == {(1, 2, 0): 1, (1, 0, 2): 1}
prefixes = []
for pi in orders:
    f = branches
    for r in pi:
        f = insert(f, r)
    assert all(f[a, b, c] == f[a, c, b] for a, b, c in f)
    prefixes.append(f)
states = sorted(set().union(*prefixes))
weights = [[f[a] for a in states] for f in prefixes]

def gamma_tail(S, q):
    jet = [0]*9
    for c in reversed(S):  # Horner at -1+epsilon modulo epsilon^9
        for k in range(8, 0, -1):
            jet[k] = jet[k-1] - jet[k]
        jet[0] = c - jet[0]
    tail = []
    for s in range(5):
        j = q-s
        g = (-1)**(j % 2) * jet[2*s]
        tail.append(g)
        for k in range(min(j, 8-2*s)+1):
            jet[2*s+k] -= g*comb(j, k)*(-1)**((j-k) % 2)
    assert not any(jet)
    return tail[::-1]  # gamma_(q-4), ..., gamma_q

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [v//g for v in p]

def negrem(a, b):
    # Positive scaling at every division step preserves Sturm signs.
    r = list(a)
    while len(r) >= len(b):
        shift = len(r)-len(b)
        g = gcd(r[-1], b[-1])
        m = abs(b[-1])//g
        v = (r[-1]//g)*(1 if b[-1] > 0 else -1)
        r = [m*x for x in r]
        for j, x in enumerate(b):
            r[shift+j] -= v*x
        r = primitive(r)
    return [-x for x in r]

def variations(values):
    signs = [x > 0 for x in values if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    p = primitive(p)
    chain = [p]
    if len(p) > 1:
        chain.append(primitive(j*p[j] for j in range(1, len(p))))
        while len(chain[-1]) > 1:
            r = negrem(chain[-2], chain[-1])
            if not r:
                break
            chain.append(r)
    at_minus = []
    at_plus = []
    for f in chain:
        j = next(j for j, x in enumerate(f) if x)
        at_minus.append(f[j]*(-1)**(j % 2))
        at_plus.append(f[j])
    V = (variations(f[-1]*(-1)**((len(f)-1) % 2) for f in chain),
         variations(at_minus), variations(at_plus),
         variations(f[-1] for f in chain))
    counts = [V[k]-V[k+1] for k in range(3)]  # negative, zero, positive
    if len(chain[-1]) > 1:  # gcd contributes the remaining multiplicities
        extra = sturm(chain[-1])[1]
        counts = [a+b for a, b in zip(counts, extra)]
    return V, tuple(counts), len(chain[-1])-1

profiles = [Counter() for pi in orders]
hits = []
tested = skipped = 0
for n in range(1, 129):
    r, i, q = 12*n, 2*n+1, 2*n+3
    d = 2*q
    halves = [[] for pi in orders]
    for j in range(q+1):
        b = (2*i+1, 2*j, 2*(d-j))
        K = [transition(r, a, b) for a in states]
        assert min(K) >= 0
        for H, row in zip(halves, weights):
            H.append(sum(k*w for k, w in zip(K, row)))
    for idx, (pi, H) in enumerate(zip(orders, halves)):
        S = H + H[-2::-1]  # exact y,z symmetry of prefix and determinant
        tail = gamma_tail(S, q)
        D = primitive(g*comb(q-4+k, k) for k, g in enumerate(tail))
        if not D:
            profiles[idx]["identically zero"] += 1
            skipped += 1
            continue
        tested += 1
        V, counts, gcddeg = sturm(D)
        deg = len(D)-1
        profiles[idx][(deg, V, counts, gcddeg)] += 1
        if n == 1 and idx == 0:
            print("Example: word", (2,)+pi+(r,), "i", i, "S ascending", S,
                  "gamma tail ascending", tail, "primitive derivative ascending", D,
                  "Sturm V(-inf,0-,0+,+inf)", V, flush=True)
        if sum(counts) < deg:
            hits.append(((2,)+pi+(r,), i))
            if len(hits) == 1:
                print("FIRST HIT: word, i =", hits[0], "primitive derivative =", D,
                      "Sturm variations =", V, "real counts =", counts,
                      "full integer S ascending =", S, flush=True)
    column.cache_clear()
    if n % 32 == 0:
        print("Through n =", n, "tested =", tested, "skipped =", skipped,
              "hits =", len(hits), flush=True)

print("Profiles: (actual degree, Sturm variations, real multiplicities by sign, gcd degree)")
for pi, profile in zip(orders, profiles):
    print(pi, dict(profile))
print("Total tested:", tested, "zero derivatives:", skipped, "deficits:", len(hits))
```
