```python
from collections import defaultdict
from itertools import permutations, product

rho = (2, 1, 0)
alternant = [(p, (-1)**sum(p[i] < p[j] for i in range(3) for j in range(i+1, 3)))
             for p in permutations(rho)]

def gt(a, b):
    # Cell a precedes cell b in reading order; odd letters are barred.
    return a > b or (a == b and a % 2 == 1)

def experiment(m):
    h = m + 1
    n = 3*h
    mu, nu = (2*h, h, 0), (2*m, h, 2)

    # Pack q-polynomials as integers. Even after the six alternant terms,
    # each signed numerator coefficient has absolute value <= 6 * 6**n.
    bits = (12 * 6**n).bit_length() + 1
    base = 1 << bits
    table = {(): {(0, 0): 1}}
    for r in range(2*h):                 # rows of mu' from bottom to top
        width = 2 if r < h else 1
        new = {}
        for u in product(range(6), repeat=width):
            letters = tuple(v//2 for v in u)
            if len(set(letters)) != width:
                continue
            da, db = letters.count(0), letters.count(1)
            neg = sum(v % 2 for v in u)
            sign = (-1)**neg
            dest = defaultdict(int)
            for lower, weights in table.items():
                if width == 2 and lower and letters[1] == lower[0]//2:
                    continue
                maj = sum(((2*h, h)[j] - r) for j in range(width)
                          if lower and gt(u[j], lower[j]))
                coinv = 0
                if width == 2:
                    w = lower[0] if lower else 6   # infinity below bottom
                    inversions = gt(u[0], u[1]) + gt(u[0], w) + gt(u[1], w)
                    coinv = int(inversions % 2 == 0)  # u,v,w clockwise
                # B = n+h: allocate one shift per cell and per triple.
                degree = maj + m*(width - neg + int(width == 2) - coinv)
                shift = bits*degree
                for (a, b), value in weights.items():
                    dest[a+da, b+db] += (sign*value) << shift
            new[u] = dest
        table = new

    mono = defaultdict(int)
    for weights in table.values():
        for key, value in weights.items():
            mono[key] += value
    for a in range(n+1):
        for b in range(n-a+1):
            c = n-a-b
            assert mono[a,b] == mono[b,a] == mono[a,c]

    def quotient(value):
        p = []
        while value:
            c = value % base
            if c >= base//2:
                c -= base
            p.append(c)
            value = (value-c) >> bits
        for _ in range(n):               # exact polynomial division by q-1
            if not p:
                break
            assert sum(p) == 0
            acc = 0
            out = []
            for c in p[:-1]:
                acc -= c
                out.append(acc)
            p = out
        return p

    schur = {}
    for a in range(n, -1, -1):
        for b in range(min(a, n-a), -1, -1):
            c = n-a-b
            if not 0 <= c <= b:
                continue
            lam = (a,b,c)
            value = 0
            for perm, sign in alternant:
                ex = tuple(lam[j] + rho[j] - perm[j] for j in range(3))
                if min(ex) >= 0:
                    value += sign * mono[ex[:2]]
            schur[lam] = quotient(value)

    nz = {lam for lam,p in schur.items() if p}
    below = {lam for lam in schur if lam[0] <= nu[0] and lam[2] >= nu[2]}
    hits = [(lam,d,c) for lam,p in schur.items() for d,c in enumerate(p) if c < 0]
    print(f"m={m} mu={mu[:2]} k={-m} nu={nu} tested={len(schur)} "
          f"nonzero={len(nz)} negative={len(hits)} "
          f"positive_q_entries={sum(c>0 for p in schur.values() for c in p)} "
          f"mu_zero={not schur[mu]} support_equals_downset={nz == below}")
    for lam in [nu] + sorted(below-{nu}, reverse=True)[:1]:
        p = schur[lam]
        terms = [(d,c) for d,c in enumerate(p) if c]
        print("  lambda", lam, "first", terms[:3], "last", terms[-1:],
              "value_at_1", sum(p))
    if hits:
        hits.sort(key=lambda hit: (sum(abs(x-y) for x,y in zip(hit[0],nu)), hit[1]))
        print("  certificate (lambda,d,coefficient):", hits[0])

for m in (2, 3, 4, 5):
    experiment(m)
```
