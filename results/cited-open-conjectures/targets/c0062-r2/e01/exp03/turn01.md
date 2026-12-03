```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product

cube = list(product(range(3), repeat=3))
zero = (0, 0, 0)
target = (2, 2, 2)

# Univariate integer polynomials, ascending coefficient order.
def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def addto(a, b, shift=0, scale=1):
    if not b or not scale:
        return
    a.extend([0] * max(0, shift + len(b) - len(a)))
    for i, v in enumerate(b, shift):
        a[i] += scale * v

def muladd(a, b, c, shift=0):
    for j, v in enumerate(c):
        addto(a, b, shift + j, v)

def times_binomial(p, n):
    a = p + [0] * n
    for i, v in enumerate(p, n):
        a[i] -= v
    return a

def divide_binomial(p, n):
    if not p:
        return []
    assert len(p) > n
    a = p[:]
    for i in range(n, len(a)):
        a[i] += a[i-n]
    assert not any(a[-n:]), ("nonzero polynomial remainder", n)
    return a[:-n]

# Each signed exponent map e represents prod_n (1-t^n)^e[n].
def sum_products(terms):
    den = Counter()
    for e in terms:
        for n, v in e.items():
            den[n] = max(den[n], -v)
    ans = []
    for e in terms:
        f = den.copy()
        f.update(e)
        p = [1]
        for n, v in sorted(f.items()):
            assert v >= 0
            for _ in range(v):
                p = times_binomial(p, n)
        addto(ans, p)
    trim(ans)
    for n, v in den.items():
        for _ in range(v):
            ans = divide_binomial(ans, n)
    return ans

def hook_exponents(shape, k, i, j):
    a = shape[i] - j
    l = sum(w >= j for w in shape[i+1:])
    return k*a + l + 1, k*(a+1) + l

@cache
def psi(big, small, k):
    old = small + (0,)
    cols = {j for i, w in enumerate(big) for j in range(old[i]+1, w+1)}
    e = Counter()
    for i, w in enumerate(small):
        if big[i] == w:
            continue
        for j in range(1, w+1):
            if j not in cols:
                sn, sd = hook_exponents(small, k, i, j)
                bn, bd = hook_exponents(big, k, i, j)
                e.update((sn, bd))
                e.subtract((sd, bn))
    return e

def monomial_table(lam, k):
    hook = Counter(hook_exponents(lam, k, i, j)[0]
                   for i, w in enumerate(lam) for j in range(1, w+1))
    hook[1] -= sum(lam)
    levels = [[()]]
    for m in (1, 2, 3):
        levels.append([tuple(w-v for w, v in zip(lam, d))
                       for d in product(range(3), repeat=m) if sum(d) <= 2])
    groups = defaultdict(list)

    def visit(big, deficits, weight):
        m = len(big)
        if m == 1:  # The remaining one-row monomial has coefficient 1.
            groups[tuple(reversed(deficits))].append(weight)
            return
        for small in levels[m-1]:
            if all(big[i] >= w >= big[i+1] for i, w in enumerate(small)):
                e = weight.copy()
                e.update(psi(big, small, k))
                h = sum(lam[:m-1]) - sum(small)
                visit(small, deficits + (h,), e)

    visit(lam, (), hook)
    return {h: sum_products(groups[h]) for h in cube}, sum(map(len, groups.values()))

# Multiply root factors modulo (y1^3,y2^3,y3^3).
def kernel(factors):
    out = {zero: [1]}
    for i, j, coeffs in factors:
        new = defaultdict(list)
        for h, p in out.items():
            for n, c in enumerate(coeffs):
                g = tuple(v + n*(i <= s < j) for s, v in enumerate(h))
                if max(g) <= 2:
                    muladd(new[g], p, c)
        out = {g: trim(p) for g, p in new.items() if any(p)}
    return out

delta = kernel([(i, j, ([1], [-1, 1], [0, -1, 1]))
                for i in range(4) for j in range(i+1, 4)])

# Independently verify all 27 normalized monomials by the first
# Macdonald difference-operator eigenidentity, over Z[t] itself.
D = [kernel([(min(i,j), max(i,j),
              ([0,1], [-1,1], [-1,1]) if i < j
              else ([1], [1,-1], [1,-1]))
             for j in range(4) if j != i]) for i in range(4)]

def check_eigenidentity(lam, k, M):
    lhs = {h: [] for h in cube}
    for v, p in M.items():
        prev, cur = (0,) + v, v + (0,)
        for i in range(4):
            ai = lam[i] + prev[i] - cur[i]
            for g, c in D[i].items():
                h = tuple(a+b for a, b in zip(v, g))
                if max(h) <= 2:
                    muladd(lhs[h], p, c, k*ai)
    for h in cube:
        for i in range(4):
            addto(lhs[h], M[h], k*lam[i]+3-i, -1)
        assert not any(lhs[h]), ("Macdonald eigenidentity", lam, k, h)

for r, k in product((6, 8, 10), (2, 3, 5)):
    lam = (r+3, r, r-3, 0)
    M, paths = monomial_table(lam, k)
    check_eigenidentity(lam, k, M)
    A = []
    for h, p in M.items():
        g = tuple(a-b for a, b in zip(target, h))
        muladd(A, p, delta.get(g, []))
    trim(A)
    assert A
    lo = next(i for i, v in enumerate(A) if v)
    neg = [i for i, v in enumerate(A) if v < 0]
    print(dict(r=r, k=k, paths=paths, low=lo, high=len(A)-1,
               first=A[lo:lo+3], last=A[-3:],
               minimum_on_interval=min(A[lo:]), interior_zeros=A[lo:].count(0),
               negative_count=len(neg), coefficient_sum=sum(A)), flush=True)
    if neg:
        d = neg[0]
        print("WITNESS", lam, (r+1,r,r-3,2), k, d, A[d])
        for h, p in M.items():
            g = tuple(2-v for v in h)
            c = delta.get(g, [])
            print(h, "kernel", c, "normalized monomial slice",
                  [p[d-j] if 0 <= d-j < len(p) else 0 for j in range(len(c))])
```
