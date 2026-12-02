```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic
from sympy import Poly, Symbol, ZZ

t = Symbol("t")
A = [None, [1]]
c = [0, 1]  # c(1,k), unsigned Stirling numbers of the first kind

def sturm_certificate(gamma):
    g = Poly.from_list(gamma[::-1], t, domain=ZZ)
    q = g.sqf_part()
    a, b = q, q.diff()
    chain = [a]
    while not b.is_zero:
        chain.append(b)
        if b.degree() == 0:
            break
        # A positive-leading divisor makes prem a positive multiple of rem.
        divisor = b if b.LC() > 0 else -b
        r = -a.prem(divisor)
        a, b = b, r.primitive()[1]
    assert chain[-1].degree() == 0

    def sign(v):
        return "+" if v > 0 else "-" if v < 0 else "0"

    def variations(s):
        s = s.replace("0", "")
        return sum(a != b for a, b in zip(s, s[1:]))

    left = "".join(sign(p.LC() * (-1)**p.degree()) for p in chain)
    right = "".join(sign(p.TC()) for p in chain)
    return g.degree(), q.degree(), left, right, variations(left), variations(right)

start = monotonic()
passed = []
repeated = []
for n in range(2, 81):
    c = [0] + [c[k-1] + (n-1)*c[k] for k in range(1, n)] + [1]
    delta = [0]*n
    for k in range(1, n-1):
        d = n-k
        for j, a in enumerate(A[k]):
            w = c[k]*a
            delta[j+1] += w
            delta[j+d] -= w
    A.append(list(accumulate(delta))[:-1])

    D = n-2
    H = [0]*(D+1)
    for k in range(1, n+1):
        for j, a in enumerate(A[k]):
            H[j] += c[k]*a
    assert H == H[::-1] and H[0] == factorial(n-1)

    residual = H.copy()
    gamma = []
    for j in range(D//2+1):
        a = residual[j]
        gamma.append(a)
        for i in range(D-2*j+1):
            residual[j+i] -= a*comb(D-2*j, i)
    assert not any(residual)
    if n == 8:
        assert gamma == [5040, 147518, 416724, 85680]
    if n < 9:
        continue

    deg, sqdeg, left, right, vl, vr = sturm_certificate(gamma)
    if n in (9, 10):
        print("n =", n, "G ascending =", gamma, "Sturm signs =", left, right, flush=True)
    if vl-vr != sqdeg:
        print("DEFICIT: n =", n, "G ascending =", gamma, "deg Q =", sqdeg,
              "signs(-inf) =", left, "signs(0) =", right, "variations =", (vl, vr), flush=True)
        break
    passed.append(n)
    if deg != sqdeg:
        repeated.append(n)
    if n % 10 == 0:
        print("through n =", n, "deg Q =", sqdeg, "variations =", (vl, vr), flush=True)
    if monotonic()-start > 210:
        break

if passed:
    print("Certified consecutive range:", (passed[0], passed[-1]),
          "repeated-root cases:", repeated)
```
