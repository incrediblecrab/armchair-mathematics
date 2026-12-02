```python
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

def diagram(parts):
    return {(i, j) for i, n in enumerate(parts, 1) for j in range(i, i+n)}

outer, inner = diagram((8, 6, 5, 3, 1)), diagram((5, 2))
seed = outer - inner

def dilate(indices, s):
    blocks = {}
    start = 1
    for i in range(1, 9):
        stop = start + (s if i in indices else 1)
        blocks[i] = range(start, stop)
        start = stop
    def expand(shape):
        return {(a, b) for i, j in shape for a in blocks[i] for b in blocks[j] if a <= b}
    def parts(shape):
        p = tuple(sum(i == r for i, j in shape) for r in range(1, max(i for i, j in shape)+1))
        assert all(a > b for a, b in zip(p, p[1:])) and diagram(p) == shape
        return p
    A, B = expand(outer), expand(inner)
    assert B <= A and A-B == expand(seed)
    return A-B, parts(A), parts(B)

def times_linear(poly, c):
    return [a + c*b for a, b in zip([0]+poly, poly+[0])]

def evaluate(poly, t):
    v = 0
    for a in reversed(poly):
        v = v*t + a
    return v

def compute(indices, s):
    shape, lam, mu = dilate(indices, s)
    cells = sorted(shape)
    m = len(cells)
    index = {x:k for k, x in enumerate(cells)}
    height = []
    ideals = [0]
    for k, (i, j) in enumerate(cells):
        pred = [index[x] for x in ((i-1,j), (i,j-1)) if x in index]
        height.append(1 + max((height[u] for u in pred), default=0))
        need = sum(1 << u for u in pred)
        ideals += [I | (1 << k) for I in ideals if I & need == need]
    h = max(height)
    d = m-h
    ix = {I:r for r, I in enumerate(ideals)}
    assert ideals[-1] == (1 << m)-1
    edges = [[] for _ in cells]
    extensions = [1] + [0]*(len(ideals)-1)
    for r, I in enumerate(ideals[1:], 1):
        bits = I
        while bits:
            b = bits & -bits
            u = ix.get(I ^ b)
            if u is not None:
                edges[b.bit_length()-1].append((u, r))
                extensions[r] += extensions[u]
            bits -= b
    # Each I <= J has exactly one path adding J-I in row-major order.
    sweep = [edge for group in edges for edge in group]
    counts = [1]*len(ideals)
    omega = [1]
    for _ in range(d+1):
        for u, v in sweep:
            counts[v] += counts[u]
        omega.append(counts[-1])
    assert omega[1] == len(ideals)

    # Interpolate m! Omega(t) / (t(t+1)...(t+h-1)) at 1,...,d+1.
    scale = factorial(m)
    diffs = [n * (scale // factorial(j+h-1)) * factorial(j-1)
             for j, n in enumerate(omega[:-1], 1)]
    quotient = [0]*(d+1)
    basis = [1]
    for k in range(d+1):
        a, rem = divmod(diffs[0], factorial(k))
        assert rem == 0
        for i, v in enumerate(basis):
            quotient[i] += a*v
        basis = times_linear(basis, -k-1)
        diffs = [y-x for x, y in zip(diffs, diffs[1:])]
    poly = quotient
    for i in range(h):
        poly = times_linear(poly, i)
    assert poly[0] == 0 and poly[-1] == extensions[-1]
    assert evaluate(poly, d+2) == scale*omega[-1]  # held-out multichain count
    L = sum(Fraction((-1)**(j-1)*comb(d+1,j)*n, h*comb(j+h-1,h))
            for j, n in enumerate(omega[:-1], 1))
    assert L == Fraction(poly[1], scale)
    return dict(m=m, h=h, L=L, lam=lam, mu=mu, omega=omega[:-1],
                neg=[(i, Fraction(v, scale)) for i, v in enumerate(poly) if v < 0],
                zero=sum(v == 0 for v in poly[1:]))

base = compute((), 1)
print("seed: m,h,L,Omega(1..m-h+1) =", base["m"], base["h"], str(base["L"]), base["omega"])
pairs = list(combinations(range(1, 9), 2))
results = {}
for s in (2, 3, 4):
    singles = {(p,):compute((p,), s) for p in range(1, 9)}
    doubles = {pq:compute(pq, s) for pq in pairs}
    results[s] = doubles
    for (p, q), r in doubles.items():
        assert r["m"] - singles[p,]["m"] - singles[q,]["m"] + base["m"] == (s-1)**2 * ((p,q) in seed)
    for name, group in (("single", singles), ("double", doubles)):
        best = min(r["L"] for r in group.values())
        keys = [k for k, r in group.items() if r["L"] == best]
        print("s,group,cases,positive-degree terms,negative,zero =", s, name, len(group),
              sum(r["m"] for r in group.values()), sum(len(r["neg"]) for r in group.values()),
              sum(r["zero"] for r in group.values()))
        print("minimum L, indices =", str(best), keys)
        for k, r in group.items():
            if r["neg"]:
                print("NEGATIVE CERTIFICATE", s, k, r["lam"], r["mu"], r["m"], r["h"],
                      r["neg"], "Omega =", r["omega"], "single L =", [str(singles[p,]["L"]) for p in k])
        if name == "double":
            p, q = keys[0]
            r = group[p,q]
            print("minimizer: lambda,mu,m,h,Omega(1..3),single L =", r["lam"], r["mu"], r["m"],
                  r["h"], r["omega"][:3], str(singles[p,]["L"]), str(singles[q,]["L"]))
    for active in (True, False):
        group = [pq for pq in pairs if (pq in seed) == active]
        print("mixed cell present, double L below both singles, total =", active,
              sum(doubles[p,q]["L"] < min(singles[p,]["L"], singles[q,]["L"]) for p,q in group),
              len(group))
print("pairs with strictly decreasing L from s=2 to 3 to 4:",
      sum(results[2][pq]["L"] > results[3][pq]["L"] > results[4][pq]["L"] for pq in pairs), "/", len(pairs))
```
