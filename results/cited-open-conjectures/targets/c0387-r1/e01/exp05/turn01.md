```python
from math import comb
from functools import cache
from operator import mul
from collections import Counter
from fractions import Fraction

# A type is (forward, backward, bidirected), in that order.
# Exhaust all multisets of 1 through 20 paths, modulo terminal interchange.
@cache
def kernels(ell, k):
    bounded = [1]
    for _ in range(ell):
        nxt = [0] * (len(bounded) + 2*k)
        window = 0
        for i in range(len(nxt)):
            if i < len(bounded):
                window += bounded[i]
            if i >= 2*k + 1:
                window -= bounded[i - 2*k - 1]
            nxt[i] = window
        bounded = nxt

    def directed(slack):
        return comb(slack + ell - 1, ell - 1) if slack >= 0 else 0

    return tuple((directed(ell*k-z), directed(ell*k+z),
                  bounded[ell*k+z] if abs(z) <= ell*k else 0)
                 for z in range(-3*k, 3*k+1))

def rows(ell, typ, K):
    f, r, b = typ
    return [[u**f * v**r * w**b for u, v, w in kernels(ell, k)]
            for k in range(K+1)]

@cache
def transforms(d, K):
    hmat = [[(-1)**(k-j) * comb(d+1, k-j) for j in range(k+1)]
            for k in range(K+1)]
    gmat = [[comb(d-2*j, i-j) for j in range(i)]
            for i in range(d//2+1)]
    return hmat, gmat

def certificate(A, B, d):
    L = [sum(map(mul, a, b)) for a, b in zip(A, B)]
    hm, gm = transforms(d, len(L)-1)
    h = [sum(map(mul, row, L)) for row in hm]
    g = []
    for i, row in enumerate(gm):
        g.append(h[i] - sum(map(mul, row, g)))
    assert L[0] == h[0] == g[0] == 1
    assert all(h[i] == h[d-i] for i in range(d//2+1, len(h)))
    return L, h, g

def types(n):
    return [(f, r, n-f-r) for f in range(n+1) for r in range(n-f+1)]

def check_negative(a, b, d, g):
    if min(g) < 0:
        L, h, full_g = certificate(rows(2, a, d), rows(3, b, d), d)
        assert full_g == g
        print("NEGATIVE: length-2 type, length-3 type, d, L(0..d), h*, gamma")
        print(a, b, d, L, h, g, flush=True)
        raise SystemExit

counts, comparisons, smallest_ratio = Counter(), Counter(), {}
zero_cases = tested = 0
for p in range(1, 21):
    for n2 in range(p+1):
        n3 = p-n2
        d = 1+n2+2*n3
        # Full h* in small cases; otherwise independently check one coefficient
        # beyond the middle, not used to compute gamma.
        K = d if p <= 6 else d//2+1
        A = {a: rows(2, a, K) for a in types(n2)}
        B = {b: rows(3, b, K) for b in types(n3)}
        a0, b0 = (0,0,n2), (0,0,n3)
        control = certificate(A[a0], B[b0], d)
        base = control[2]
        check_negative(a0, b0, d, base)

        for a, aa in A.items():
            for b, bb in B.items():
                if a[2]+b[2] == 0 or (a[0], b[0]) < (a[1], b[1]):
                    continue
                L, h, g = certificate(aa, bb, d)
                check_negative(a, b, d, g)
                tested += 1
                zero_cases += (0 in g[1:])
                f, r = a[0]+b[0], a[1]+b[1]
                kind = "both directions" if f and r else "one direction" if f+r else "fully bidirected"
                counts[kind] += 1
                if kind != "fully bidirected":
                    relation = ("below in some coefficient" if any(x<y for x,y in zip(g,base))
                                else "identical" if g == base else "dominates, not identical")
                    comparisons[kind, relation] += 1
                    for i in range(1, len(g)):
                        if base[i] <= 0:
                            continue
                        old = smallest_ratio.get(kind)
                        if old is None or g[i]*old[1] < old[0]*base[i]:
                            smallest_ratio[kind] = (g[i], base[i], a, b, i)
                if (a,b) == ((1,0,1),(0,1,0)):
                    assert L[:3] == [1,234,3000] and g == [1,223,932]
                    print("benchmark (L, h*, gamma):", (L,h,g))
                    print("same lengths fully bidirected:", control)

    if p in (6, 12, 16, 20):
        print("completed through", p, "paths;", tested, "canonical cases", flush=True)

print("case counts:", dict(counts))
print("cases with a zero nonconstant gamma:", zero_cases)
print("matched comparisons:", dict(comparisons))
for kind, (x,y,a,b,i) in smallest_ratio.items():
    print("minimum nonconstant gamma_i / matched bidirected gamma_i:",
          kind, Fraction(x,y), "at types", a, b, "index", i, "raw values", x, y)
```
