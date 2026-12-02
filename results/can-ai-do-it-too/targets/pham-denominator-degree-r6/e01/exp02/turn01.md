```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import sympy as sp

x = sp.Symbol("x")
def poly(low_first):
    return sp.Poly.from_list(list(reversed(low_first)), x, domain=sp.QQ)

one, prune = poly([1]), poly([1, -1])

def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]

def root_counts(w, d):
    p, k = len(w), d + 2
    n = p * k
    b = tuple(map(int, w))
    threshold = n - 2 + b[-1]
    mult = Counter(n - i + b[(i - 1) % p] for i in range(1, n + 1))
    states = {(0, 0): [1] + [0] * d}
    # A word of length <= d cannot reach below threshold - 2(d-1).
    for h in range(n, threshold - 2*(d-1) - 1, -1):
        nxt = {}
        for (a, c), v in states.items():
            q = a + c + int(h >= threshold)
            for t in range((mult[h] if q else 0) + 1):
                weight = comb(q + t - 1, t) if t else 1
                z = nxt.setdefault((t, a), [0] * (d+1))
                for j in range(d+1-t):
                    z[j+t] += weight * v[j]
        states = nxt
    return list(map(sum, zip(*states.values())))

def bm(s):
    C, B, L, shift, old = [1], [1], 0, 1, Fraction(1)
    for n in range(len(s)):
        delta = Fraction(s[n]) + sum(C[j]*s[n-j] for j in range(1, L+1))
        if not delta:
            shift += 1
            continue
        T = C[:]
        C += [0] * max(0, len(B)+shift-len(C))
        scale = delta / old
        for j, v in enumerate(B):
            C[j+shift] -= scale*v
        if 2*L <= n:
            L, B, old, shift = n+1-L, T, delta, 1
        else:
            shift += 1
    return C[:L+1]

def reduced(A, Q):
    common = A.gcd(Q)
    A, Q = A.exquo(common), Q.exquo(common)
    c = Q.nth(0)
    return A.mul_ground(1/c), Q.mul_ground(1/c)

def reconstruct(s, p, num_bound):
    q = bm(s[num_bound+1-p:])
    while len(q) > 1 and not q[-1]:
        q.pop()
    a = [sum(q[j]*s[i-j] for j in range(min(i+1, len(q))))
         for i in range(len(s))]
    assert len(q)-1 <= p and not any(a[num_bound+1:])
    return reduced(poly(a[:num_bound+1]), poly(q))

hits, deficient, examples = [], [], []
for m in range(3, 9):
    p, d = 2*m, 6*m
    classes = set()
    for u in product("01", repeat=m):
        U = "".join(u)
        w = U + U.translate(str.maketrans("01", "10"))
        rots = rotations(w)
        if len(set(rots)) == p:
            classes.add(min(rots))
    hist = Counter()
    for w in sorted(classes):
        ss = [root_counts(r, d) for r in rotations(w)]
        roots = [reconstruct(s, p, 2*p-1) for s in ss]
        L = one
        for _, Q in roots:
            L = L.lcm(Q)
        L = L.mul_ground(1/L.nth(0))
        nums = [A*L.exquo(Q) for A, Q in roots]
        M = sum(nums, poly([0]))
        _, Qsum = reduced(M, L)
        A, Q = reduced(prune*M, L)
        summed = list(map(sum, zip(*ss)))
        hs = [summed[0]] + [b-a for a, b in zip(summed, summed[1:])]
        assert (A, Q) == reconstruct(hs, p, 2*p)
        hist[(int(L.degree()), int(Qsum.degree()), int(Q.degree()))] += 1
        lost = L.exquo(Qsum)
        factors = [f for f, e in lost.factor_list()[1] if f.eval(1) != 0]
        if not examples:
            examples.append((w, str(A.as_expr()), str(Q.as_expr()), hs[:9]))
        if Q.degree() < p:
            deficient.append((w, int(Q.degree()), str(lost.as_expr())))
        if factors:
            f = next((f for f in factors if not Qsum.rem(f).is_zero), factors[0])
            residues = [v.rem(f) for v in nums]
            assert any(not r.is_zero for r in residues)
            assert sum(residues, poly([0])).rem(f).is_zero
            pairs = [(str(residues[i].as_expr()), str(residues[i+m].as_expr()))
                     for i in range(m)]
            hits.append((w, str(f.as_expr()), str(L.as_expr()), pairs,
                         str(A.as_expr()), str(Q.as_expr()), hs))
    print("m =", m, "classes =", len(classes),
          "histogram (individual LCD degree, sum denominator degree, H denominator degree):",
          dict(sorted(hist.items())), flush=True)

print("All degree-deficient cases (canonical P, reduced degree, LCD/Qsum):", deficient)
print("Summation-loss hits:", [(v[0], v[1]) for v in hits])
if hits:
    w, f, L, pairs, A, Q, hs = hits[0]
    print("First witness, 0=W and 1=B:", w, "factor:", f, "LCD:", L)
    print("Paired numerators modulo factor, rotations i and i+p/2:", pairs)
    print("Reduced H numerator:", A, "denominator:", Q)
    print("Level counts through 3p:", hs)
else:
    print("Smallest example (P, H numerator, H denominator, initial levels):", examples[0])
```
