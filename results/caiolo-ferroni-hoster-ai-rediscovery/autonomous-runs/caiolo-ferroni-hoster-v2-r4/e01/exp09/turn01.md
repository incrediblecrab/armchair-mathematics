```python
from functools import cache
from itertools import accumulate
from math import comb, factorial, gcd
from time import monotonic

@cache
def R(n, l, m):
    # [u^n/n!] exp(l*u) (exp(u)-1)^m / m!
    if m < 0 or m > n:
        return 0
    if n == 0:
        return int(m == 0)
    return (l + m) * R(n - 1, l, m) + R(n - 1, l, m - 1)

@cache
def mixed(P, Q, c):
    # Partition the c old mixed blocks into l groups. Attach vertices
    # to these, then match the m new nonempty left and right groups.
    out = [0] * (c + min(P, Q) + 1)
    for l in range(c + 1):
        s = R(c, 0, l)
        if s:
            for m in range(min(P, Q) + 1):
                out[l + m] += s * factorial(m) * R(P, l, m) * R(Q, l, m)
    return tuple((k, v) for k, v in enumerate(out) if v)

@cache
def H(p, q, c):
    if p > q:
        return H(q, p, c)
    r = p + q + c - 1
    if r == 0:
        return (1,)
    # Props. 4.6–4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
    # An upper flat of gap d contributes -(-1)^d (1+x+...+x^d) H_upper.
    diff = [0] * (r + 2)
    diff[r] = (-1)**r
    for i in range(p + 1):
        for j in range(q + 1):
            choose = comb(p, i) * comb(q, j)
            for k, v in mixed(p - i, q - j, c):
                d = p + q + c - i - j - k
                if not d:
                    continue
                scale = choose * v * (1 if d % 2 else -1)
                for h, coef in enumerate(H(i, j, k)):
                    z = scale * coef
                    diff[h] += z
                    diff[h + d + 1] -= z
    out = tuple(accumulate(diff[:r + 1]))
    assert out[-1] == 0
    out = out[:-1]
    assert out == out[::-1] and min(out) > 0
    return out

def primitive(f):
    g = gcd(*f)
    return [v // g for v in f]

def sturm(f):
    # Integer Sturm sequence: every normalization factor is positive.
    A = primitive(f)
    B = primitive([i * A[i] for i in range(1, len(A))])
    signs = []
    def record(P):
        s = 1 if P[-1] > 0 else -1
        signs.append((s * (-1)**(len(P)-1), s))
    record(A)
    while B:
        record(B)
        if len(B) == 1:
            break
        C = A[:]
        while len(C) >= len(B):
            k = len(C) - len(B)
            g = gcd(C[-1], B[-1])
            u = abs(B[-1]) // g
            v = C[-1] // g * (1 if B[-1] > 0 else -1)
            C = [u*z for z in C]
            for i, z in enumerate(B):
                C[k+i] -= v*z
            while C and C[-1] == 0:
                C.pop()
            if C:
                C = primitive(C)
        if not C:
            import sympy as sp
            x = sp.Symbol("x")
            S = sp.Poly.from_list(list(reversed(f)), x).sqf_part()
            return sturm([int(z) for z in reversed(S.all_coeffs())])
        A, B = B, [-z for z in C]
    return (len(f)-1,) + tuple(
        sum(s[i] != t[i] for s, t in zip(signs, signs[1:])) for i in (0, 1)
    )

assert H(3, 3, 0) == (31, 481, 1075, 481, 31)
start = monotonic()
def sweep():
    count = 0
    for a, end in [(3,40), (4,32), (5,26), (6,22), (7,20), (8,20),
                   (9,18), (10,18), (11,16), (12,16), (13,16), (14,16),
                   (15,16), (16,16)]:
        results = []
        for b in range(a, end + 1):
            h = H(a, b, 0)
            # Independent constant-term check from [z] chromatic(K_{a,b},z).
            assert h[0] == sum((-1)**(a-k) * R(a,0,k) * factorial(k-1) * k**b
                               for k in range(1,a+1))
            ds, vm, vp = sturm(h)
            count += 1
            if vm - vp < ds:
                print("COUNTEREXAMPLE", a, b, "H ascending", h,
                      "squarefree degree,V(-inf),V(+inf)", (ds,vm,vp), flush=True)
                return
            results.append((ds == len(h)-1, vm == ds, vp == 0))
            if (a,b) in {(3,4), (3,7), (6,6)}:
                print("sample", (a,b), h, (ds,vm,vp), flush=True)
        print("a,b-range", a, (a,end), "all (squarefree,V-=degree,V+=0):",
              all(all(z) for z in results), "elapsed", round(monotonic()-start,2),
              flush=True)
    print("graphs certified", count, flush=True)

sweep()
```
