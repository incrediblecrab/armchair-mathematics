```python
from functools import cache
from itertools import accumulate, zip_longest
from sympy import Matrix, ZZ, factor
from sympy.polys.rings import ring

R, t = ring("t", ZZ)
one, zero = R.one, R.zero

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((v,) + p for v in range(min(n, cap), 0, -1)
                 for p in parts(n-v, v))

@cache
def bounded(caps, total):
    if not caps:
        return ((),) if total == 0 else ()
    return tuple((v,) + w for v in range(min(total, caps[0])+1)
                 for w in bounded(caps[1:], total-v))

@cache
def tables(rows, cols):
    if not rows:
        return int(not any(cols))
    return sum(tables(rows[1:], tuple(c-v for c, v in zip(cols, vs)))
               for vs in bounded(cols, rows[0]))

# h_rho = sum_sigma tables(rho,sigma) m_sigma.
# Hence D_i = (-1)^i sum inv[rho,nu] e_nu h_rho^perp.
terms = {}
for i in range(1, 5):
    ps = parts(i, i)
    inv = Matrix([[tables(u, v) for v in ps] for u in ps]).inv()
    assert all(c.is_Integer for c in inv)
    terms[i] = [(u, v, (-1)**i * int(inv[b, c]))
                for b, u in enumerate(ps) for c, v in enumerate(ps)
                if inv[b, c]]

@cache
def conj(s):
    return tuple(sum(x >= c for x in s) for c in range(1, max(s, default=0)+1))

@cache
def gaussian(n, r):
    if r == 0 or r == n:
        return one
    return gaussian(n-1, r) + t**(n-r)*gaussian(n-1, r-1)

@cache
def stripdown(s, r, vertical):
    p = conj(s) if vertical else s
    caps = tuple(x-y for x, y in zip(p, p[1:]+(0,)))
    moves = []
    for vs in bounded(caps, r):
        b = tuple(x-v for x, v in zip(p, vs) if x > v)
        w = one
        if vertical:
            # [P_s] e_r P_{b'} by (6.6).
            for c, v in zip(caps, vs):
                w = w * gaussian(c, v)
            b = conj(b)
        else:
            # [P_b] h_r^perp P_s: one-variable HL branching.
            upper = conj(s)
            lower = conj(b) + (0,)*(len(upper)+1-len(conj(b)))
            delta = tuple(u-l for u, l in zip(upper, lower)) + (0,)
            for j in range(len(upper)):
                if delta[j] == 0 and delta[j+1] == 1:
                    w = w * (one - t**(lower[j]-lower[j+1]))
        moves.append((b, w))
    return moves

@cache
def paths(s, strips, vertical):
    if not strips:
        return {s: one}
    out = {}
    for b, w in stripdown(s, strips[0], vertical):
        for g, u in paths(b, strips[1:], vertical).items():
            out[g] = out.get(g, zero) + w*u
    return out

@cache
def dist(s, b):
    return sum(s) - sum(min(x, y) for x, y in zip(s, b))

@cache
def D(i, s, b):
    if dist(s, b) > i:
        return zero
    ans = zero
    for rho, nu, c in terms[i]:
        h, e = paths(s, rho, False), paths(b, nu, True)
        for g in h.keys() & e.keys():
            ans = ans + c*h[g]*e[g]
    return ans

def dominated(b, s):
    return all(x <= y for x, y in zip_longest(accumulate(b), accumulate(s),
                                               fillvalue=sum(s)))

def normalize(f, g, lam, k):
    # Return degrees 3k,...,5k-1 inclusive, with the 3k shift removed.
    v = [0]*(2*k)
    for shift, pol in ((0, f), (k, g)):
        for (e,), c in pol.items():
            if shift+e < len(v):
                v[shift+e] += int(c)
    for i, row in enumerate(lam):
        for j in range(1, row+1):
            L = 1 + sum(x >= j for x in lam[i+1:]) + k*(row-j)
            w, carry = [], 0
            for z, c in enumerate(v):
                carry += c - (v[z-L] if z >= L else 0)
                w.append(carry)
            v = w
    return v

def stats(v, offset):
    m = min(v)
    return {"minimum": (m, offset+v.index(m)),
            "zeros": v.count(0), "negative": sum(x < 0 for x in v),
            "first_nonzero": next(((offset+j, x) for j, x in enumerate(v) if x), None),
            "last": v[-1]}

for a in (4, 5, 7):
    lam, mu = (a+2, a+1, a, 2, 1), (a+1, a, a-1, 3, 2, 1)
    n = sum(lam)
    assert sum(mu) == n and dist(lam, mu) == 3
    states = [b for b in parts(n, n) if b != lam and dominated(b, lam)]
    F = [{lam: one}]
    for j in range(1, 5):
        row = {}
        for b in states:
            if dist(lam, b) > j or dist(b, mu) > 4-j:
                continue
            x = zero
            for i in range(1, j+1):
                for s, w in F[j-i].items():
                    if dist(s, b) <= i:
                        x = x - w*D(i, s, b)
            if x:
                row[b] = x
        F.append(row)
    assert all(mu not in F[j] for j in range(3))
    f, g = (F[j].get(mu, zero) for j in (3, 4))
    print("a,lambda,mu =", a, lam, mu, flush=True)
    print("F3 =", factor(f.as_expr()), " F4 =", factor(g.as_expr()), flush=True)
    for k in (41, 67):
        v = normalize(f, g, lam, k)
        fourth = normalize(zero, g, lam, k)[k:]
        print("k", k, "isolated", stats(v[:k], 3*k),
              "collision", stats(v[k:], 4*k),
              "fourth alone", stats(fourth, 4*k), flush=True)
```
