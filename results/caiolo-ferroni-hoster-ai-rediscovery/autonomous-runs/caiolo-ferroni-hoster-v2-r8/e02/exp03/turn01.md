```python
from collections import Counter
import sympy as sp

x = sp.symbols("x")
hyp, lower, points, spanrank = {}, {}, {}, {}
bottom = (0, 0, 1)

def binary_rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)

# T=(n,p,t): dimension n, polar rank 2p; t is the Arf sign
# if q vanishes on the radical, and is zero otherwise.
for n in range(13):
    for p in range(n // 2 + 1):
        for t in (1, -1, 0):
            if (t == -1 and p == 0) or (t == 0 and n == 2*p):
                continue
            T = (n, p, t)
            pairmask = sum(1 << (2*i) for i in range(p))
            linear = 3 if t == -1 else (1 << (2*p) if t == 0 else 0)
            q = [((v & (v >> 1) & pairmask).bit_count()
                  + (v & linear).bit_count()) % 2 for v in range(1 << n)]
            points[T] = (q.count(0) - 1, q.count(1))
            spanrank[T] = tuple(binary_rank(v for v in range(1, 1 << n)
                                            if q[v] == e) for e in (0, 1))

            # W[a] = sum_v (-1)^(q(v)+a.v).
            W = [1 - 2*b for b in q]
            for i in range(n):
                s = 1 << i
                for j in range(0, len(W), 2*s):
                    for k in range(j, j+s):
                        W[k], W[k+s] = W[k]+W[k+s], W[k]-W[k+s]
            assert W[0] == t * (1 << (n-p))
            hyp[T] = Counter()
            for a in range(1, 1 << n):
                # If ker(a) cuts the radical, polar rank is unchanged.
                # Otherwise its image is a hyperplane in a symplectic space.
                pp = p if a >> (2*p) else p-1
                g = (W[0] + W[a]) // 2
                tt = (g > 0) - (g < 0)
                U = (n-1, pp, tt)
                assert U in lower and g == tt * (1 << (n-1-pp))
                hyp[T][U] += 1

            level = Counter({T: 1})
            lower[T] = dict(level)
            gaussian = 1
            for d in range(1, n+1):
                chains = Counter()
                for U, mult in level.items():
                    for V, count in hyp[U].items():
                        chains[V] += mult * count
                divisor = (1 << d) - 1
                assert all(c % divisor == 0 for c in chains.values())
                level = {V: c // divisor for V, c in chains.items()}
                gaussian = gaussian * ((1 << (n-d+1)) - 1) // divisor
                assert sum(level.values()) == gaussian
                lower[T].update(level)

def primitive(P):
    return P.clear_denoms(convert=True)[1].primitive()[1].to_field()

def sturm_data(h):
    P = sp.Poly.from_list(h[::-1], x, domain=sp.QQ)
    S = primitive(P.sqf_part())
    seq = [S, primitive(S.diff())]
    while seq[-1].degree() > 0:
        R = -seq[-2].rem(seq[-1])
        assert not R.is_zero
        seq.append(primitive(R))  # only positive rescalings
    def variations(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (S.degree(),
            variations([(-1)**A.degree() * A.LC() for A in seq]),
            variations([A.eval(0) for A in seq]))

results = {}
for e in (0, 1):
    flat = {T for T in lower if all(points[U][e] < points[T][e] for U in hyp[T])}
    assert flat == {T for T in lower if spanrank[T][e] == T[0]}
    F, mu = {bottom: [1]}, {bottom: 1}
    for T in sorted(flat - {bottom}):
        n = T[0]
        proper = [(U, c) for U, c in lower[T].items() if U != T and U in flat]
        mu[T] = -sum(c * mu[U] for U, c in proper)
        f = [0] * (n+1)
        for U, c in proper:
            d = n-U[0]
            for i, b in enumerate(F[U]):
                weight = -((-1)**d) * c * b
                for j in range(d+1):
                    f[i+j] += weight
        F[T] = f                         # (FQ)_{0,T}=0
        h = f.copy()
        for U, c in proper:
            d = n-U[0]
            for i, b in enumerate(F[U]):
                h[i+d] += (-1)**d * c * b  # H*=FC
        assert h.pop() == 0
        assert h == h[::-1] and h[0] == (-1)**n * mu[T] and min(h) > 0
        if n in (6, 8, 10, 12) and T[1]*2 == n:
            results[n, T[2], e] = (points[T][e], h, sturm_data(h))

assert len(results) == 16
print("rank form fiber columns | ascending first half of H* (reflect for second half) | sqf_degree V(-inf) V(0)")
for n in (6, 8, 10, 12):
    for t in (1, -1):
        for e in (0, 1):
            N, h, certificate = results[n, t, e]
            print(n, "+" if t == 1 else "-", e, N, "|", h[:n//2], "|", *certificate)
```
