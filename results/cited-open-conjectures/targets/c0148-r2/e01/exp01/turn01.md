```python
from collections import Counter, defaultdict
from itertools import permutations, product
import sympy as sp

q = sp.symbols("q")
delta = (2, 1, 0)
alternant = [
    (p, (-1)**sum(p[i] < p[j] for i in range(3) for j in range(i+1, 3)))
    for p in permutations(delta)
]

# 0,1,2,3,4,5 encode 1,bar(1),2,bar(2),3,bar(3).
# The first argument is earlier in reading order, so only a barred tie descends.
def gt(u, v):
    return int(u > v or (u == v and u % 2 == 1))

def experiment(a, b, h):
    n = a + b
    heights = (a, b)
    dp = {(): {(0, 0, 0): 1}}
    for r in range(1, a + 1):  # bottom to top in mu'
        width = 1 + int(r <= b)
        nxt = {}
        for top in product(range(6), repeat=width):
            letters = tuple(v // 2 for v in top)
            if len(set(letters)) != width:
                continue
            neg = sum(v % 2 for v in top)
            i1, i2 = letters.count(0), letters.count(1)
            dst = defaultdict(int)
            for bot, tab in dp.items():
                if width == 2 and bot and letters[1] == bot[0] // 2:
                    continue
                maj = sum((heights[j] - r + 1) * gt(v, bot[j])
                          for j, v in enumerate(top)) if bot else 0
                coinv = 0
                if width == 2:
                    u, v = top
                    w = bot[0] if bot else 6  # infinity below the diagram
                    # (u,v,w) is clockwise; even permutations are clockwise.
                    coinv = int((gt(u, v) + gt(u, w) + gt(v, w)) % 2 == 0)
                # The row offsets h*(width + [width=2]) sum to h*(a+2*b).
                shift = maj + h * (width + int(width == 2) - neg - coinv)
                sign = (-1)**neg
                for (i, j, d), c in tab.items():
                    dst[i+i1, j+i2, d+shift] += sign*c
            nxt[top] = {key: c for key, c in dst.items() if c}
        dp = nxt

    raw = defaultdict(Counter)
    for tab in dp.values():
        for (i, j, d), c in tab.items():
            raw[i, j, n-i-j][d] += c
    raw = {x: {d: c for d, c in p.items() if c} for x, p in raw.items()}
    assert all(raw.get(y, {}) == p for x, p in raw.items() for y in permutations(x))

    den = sp.Poly((q-1)**n, q, domain=sp.ZZ)
    # Strip the predicted common q-integers only AFTER computing each Schur
    # coefficient from (2.5); a failed factor prediction cannot hide a negative.
    args = [a-j+1-h*int(j <= b) for j in range(1, a+1)] + list(range(1, b+1))
    common = sp.Poly(1, q, domain=sp.ZZ)
    for m in args:
        assert m >= 1
        common *= sp.Poly.from_list([1]*m, q, domain=sp.ZZ)

    print(f"\nmu={(a,b)}, k={-h}, common q-integer arguments={sorted(m for m in args if m>1)}")
    print("Nonzero targets: lambda, residual lowest degree, residual coefficients ascending")
    tested, nonzero = Counter(), Counter()
    neg_terms = []
    for i in range(n, -1, -1):
        for j in range(min(i, n-i), -1, -1):
            k = n-i-j
            if not 0 <= k <= j:
                continue
            lam = (i, j, k)
            length = sum(v > 0 for v in lam)
            tested[length] += 1
            num = Counter()
            for p, sign in alternant:
                x = tuple(lam[t] + delta[t] - p[t] for t in range(3))
                for d, c in raw.get(x, {}).items():
                    num[d] += sign*c
            P = sp.Poly.from_dict({(d,): c for d, c in num.items() if c}, (q,), domain=sp.ZZ)
            F = P.exquo(den)
            if F.is_zero:
                continue
            nonzero[length] += 1
            neg_terms.extend((lam, d, int(c)) for (d,), c in F.terms() if c < 0)
            R, rem = F.div(common)
            if not rem.is_zero:
                print("Common factor failed; printing full coefficient for", lam)
                R = F
            lo, hi = R.terms()[-1][0][0], R.degree()
            print(lam, lo, [int(R.nth(d)) for d in range(lo, hi+1)])
    print("tested by length:", dict(tested), "nonzero:", dict(nonzero),
          "negative terms:", neg_terms)

for h in (2, 3):
    for a in (3*h-1, 3*h):
        experiment(a, 2*h-1, h)
```
