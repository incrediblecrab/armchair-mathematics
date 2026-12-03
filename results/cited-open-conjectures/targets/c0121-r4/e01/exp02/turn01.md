```python
from functools import cache
from fractions import Fraction
from itertools import product

T = ((0, 3), (3, 6), (0, 6), (0, 2), (3, 5), (6, 8))
zero = (0,) * 6
unit = tuple(tuple(int(i == j) for i in range(6)) for j in range(6))

def mul_vectors(P, Q):
    out = {}
    for u, a in P.items():
        for v, b in Q.items():
            w = tuple(x + y for x, y in zip(u, v))
            out[w] = out.get(w, 0) + a*b
    return out

@cache
def arc(a, b):
    if a > b:
        return arc(b, a)
    if b - a in (1, 8):
        return {zero: 1}
    if (a, b) in T:
        return {unit[T.index((a, b))]: 1}
    for h, (u, v) in enumerate(T):
        if a < u < b < v or u < a < v < b:
            P = mul_vectors(arc(a, u), arc(b, v))
            Q = mul_vectors(arc(a, v), arc(b, u))
            for w, c in Q.items():
                P[w] = P.get(w, 0) + c
            return {tuple(x-y for x, y in zip(w, unit[h])): c
                    for w, c in P.items()}
    raise ValueError((a, b))

# Additive packing of Laurent exponents, with room for neighbor queries.
radix = 128
steps = tuple(radix**j for j in range(6))
bias = 64 * sum(steps)

def unpack(k):
    return tuple(((k + bias) // step) % radix - 64 for step in steps)

@cache
def factor(a, b):
    out = {}
    for w, c in arc(a, b).items():
        assert all(7*abs(x) + 2 < 64 for x in w)
        k = sum(x*step for x, step in zip(w, steps))
        assert unpack(k) == w and k not in out
        out[k] = c
    return out

def mul(P, Q):
    out = {}
    for u, a in P.items():
        for v, b in Q.items():
            k = u + v
            out[k] = out.get(k, 0) + a*b
    return out

def scan(P, tri, powers, j):
    step = steps[j]
    starts = set()
    triples = failures = extra_runs = 0
    best_n, best_d = 1, 0
    witness = gap = None
    get = P.get
    for k, b in P.items():
        a = get(k-step, 0)
        if not a:
            q = ((k+bias)//step) % radix - 64
            line = k - q*step
            if line in starts:
                extra_runs += 1
                if gap is None:
                    entries = [(p, get(line+p*step, 0)) for p in range(-63, 64)]
                    gap = (tri, powers, j+1, unpack(line),
                           [(p, c) for p, c in entries if c])
            starts.add(line)
            continue
        c = get(k+step, 0)
        if c:
            triples += 1
            n, d = b*b, a*c
            failures += n < d
            if n*best_d < best_n*d:
                best_n, best_d = n, d
                witness = (tri, powers, j+1, unpack(k), (a, b, c))
    best = (Fraction(best_n, best_d), witness) if witness is not None else None
    return triples, failures, extra_runs, best, gap

minima = {}
def record(key, result):
    if result is not None and (key not in minima or result[0] < minima[key][0]):
        minima[key] = result

monomials = triples = failures = extra_runs = 0
first_gap = None
for tri in product((1, 2), (4, 5), (7, 8)):
    i, j, k = tri
    F, G, H = factor(i, j), factor(j, k), factor(i, k)
    f, g, h = (sum(X.values()) for X in (F, G, H))
    R = {0: 1}
    for r in range(1, 6):
        R = mul(R, F)
        S = R
        for s in range(1, 7-r):
            S = mul(S, G)
            P = S
            for t in range(1, 8-r-s):
                P = mul(P, H)
                assert sum(P.values()) == f**r * g**s * h**t
                monomials += 1
                for direction in range(6):
                    nt, nf, ng, best, gap = scan(P, tri, (r, s, t), direction)
                    triples += nt
                    failures += nf
                    extra_runs += ng
                    if first_gap is None:
                        first_gap = gap
                    for key in ("global", ("degree", r+s+t),
                                ("direction", direction+1), ("triangle", tri)):
                        record(key, best)
    print("triangle", tri, "factor support sizes", (len(F), len(G), len(H)),
          "minimum", minima.get(("triangle", tri)), flush=True)

assert monomials == 280
print("monomials, positive consecutive triples, failing triples, extra support runs:",
      monomials, triples, failures, extra_runs)
print("degree minima:", {d: str(minima["degree", d][0])
                          for d in range(3, 8) if ("degree", d) in minima})
print("direction minima:", {d: str(minima["direction", d][0])
                             for d in range(1, 7) if ("direction", d) in minima})
print("global minimum and witness (triangle, powers, 1-based direction, middle exponent, ABC):",
      minima["global"])
print("first gap:", first_gap)

_, (tri, powers, d, alpha, abc) = minima["global"]
i, j, k = tri
P = {0: 1}
for side, power in zip(((i, j), (j, k), (i, k)), powers):
    for _ in range(power):
        P = mul(P, factor(*side))
line = sum(x*s for x, s in zip(alpha, steps)) - alpha[d-1]*steps[d-1]
print("minimizing slice (index, coefficient):",
      [(q, P[line+q*steps[d-1]]) for q in range(-63, 64) if line+q*steps[d-1] in P])
```
