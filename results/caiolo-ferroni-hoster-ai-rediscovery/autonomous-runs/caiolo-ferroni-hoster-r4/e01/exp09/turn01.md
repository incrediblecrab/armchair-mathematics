```python
from itertools import accumulate
from math import comb
from time import monotonic
from sympy import Poly, ZZ, symbols

t = symbols("t")
N = 72
start = monotonic()
c = [[0] * (N + 1) for _ in range(N + 1)]
S = [[0] * (N + 1) for _ in range(N + 1)]
c[0][0] = S[0][0] = 1
for n in range(1, N + 1):
    for k in range(1, n + 1):
        c[n][k] = c[n-1][k-1] + (n-1) * c[n-1][k]
        S[n][k] = S[n-1][k-1] + k * S[n-1][k]

# Independent check from Definitions 2.4, 2.8 and 3.1. Aggregating
# zeta by block count gives S(n,k); aggregating mu gives signed c(n,k).
def from_kernel(n, previous):
    h = [0] * (n-1)
    for k in range(1, n):
        d = n-k
        kernel = [(-1)**(d+j) * c[n][n-j] * S[n-j][k]
                  for j in range(d+1)]
        assert sum(kernel) == 0
        for i, prefix in enumerate(accumulate(kernel[:-1])):
            for j, a in enumerate(previous[k]):
                h[i+j] -= prefix * a
    return h

def sturm_signs(q):
    a, b = q, q.diff().primitive()[1]
    chain = [a, b]
    while b.degree() > 0:
        e = a.degree() - b.degree() + 1
        r = a.prem(b)
        assert not r.is_zero  # q is square-free
        # prem multiplies the rational remainder by LC(b)**e.
        if b.LC() > 0 or e % 2 == 0:
            r = -r
        a, b = b, r.primitive()[1]
        chain.append(b)
    def sign(v):
        return "+" if v > 0 else "-" if v < 0 else "0"
    neginf = "".join(sign((-1)**p.degree() * p.LC()) for p in chain)
    zero = "".join(sign(p.TC()) for p in chain)
    def variations(s):
        s = s.replace("0", "")
        return sum(a != b for a, b in zip(s, s[1:]))
    return neginf, zero, variations(neginf) - variations(zero)

T = [None, [1]]
H = [None, [1]]
cleared = []
for n in range(2, N + 1):
    d = n-2
    delta = [0] * n
    for k in range(1, n-1):
        for j, a in enumerate(T[k]):
            v = c[n][k] * a
            delta[j+1] += v
            delta[j+n-k] -= v
    T.append(list(accumulate(delta[:-1])))
    h = [0] * (d+1)
    for k in range(1, n+1):
        for j, a in enumerate(T[k]):
            h[j] += c[n][k] * a
    H.append(h)
    if n <= 12:
        assert from_kernel(n, H) == h

    residual = h.copy()
    gamma = []
    for i in range(d//2 + 1):
        a = residual[i]
        gamma.append(a)
        for j in range(d-2*i + 1):
            residual[i+j] -= a * comb(d-2*i, j)
    assert not any(residual)
    if n < 9:
        continue

    g = Poly.from_list(gamma[::-1], t, domain=ZZ)
    q = g.sqf_part()
    assert q.LC() > 0 and q.TC() != 0
    left, right, count = sturm_signs(q)
    if n == 9 or count != q.degree():
        print("n =", n, "H ascending =", h, "G ascending =", gamma)
        print("deg G, deg Q =", (g.degree(), q.degree()),
              "Sturm signs (-inf,0) =", (left, right),
              "distinct negative roots =", count, flush=True)
    if count != q.degree():
        assert all(from_kernel(k, H) == H[k] for k in range(2, n+1))
        print("Deficit independently confirmed from the defining kernel.")
        break
    cleared.append((n, g.degree(), q.degree(), count))
    if n in (24, 48, N):
        print("checkpoint", cleared[-1], "Sturm signs", left, right, flush=True)
    if monotonic() - start > 210:
        break
if cleared:
    print("Cleared every n from", cleared[0][0], "through", cleared[-1][0])
    print("All had floor((n-2)/2) distinct strictly negative gamma roots:",
          all(a == b == v == (n-2)//2 for n, a, b, v in cleared))
```
