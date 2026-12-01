```python
from math import comb
from time import monotonic
import sympy as S

y = S.symbols("y")

def rotated(a, b):
    d = a + b
    h = [0] * (d + 1)
    for j in range(min(a, b) + 1):
        gamma = comb(a, j) * comb(b, j) * comb(2*j, j)
        for k in range(d - 2*j + 1):
            h[j+k] += gamma * comb(d - 2*j, k)
    assert h == h[::-1] and d + 1 + h[1] == 1 + 2*(a*b + a + b)

    # Q(z) = 2^d d! H((z-1)/2), in ascending coefficient order.
    def mul_linear(p, c):
        return [v + c*w for v, w in zip([0]+p, p+[0])]
    term = [1]
    for r in range(1, d+1):
        term = mul_linear(term, 2*r-1)
    Q = [0] * (d+1)
    for k, hk in enumerate(h):
        Q = [v + hk*w for v, w in zip(Q, term)]
        if k < d:
            c = 2*(d-k)-1
            q = [0]*d
            q[-1] = term[-1]
            for r in range(d-1, 0, -1):
                q[r-1] = term[r] - c*q[r]
            assert term[0] == c*q[0]
            term = mul_linear(q, -2*k-1)
    e = d % 2
    assert not any(Q[1-e::2])
    # i^{-d} Q(ix) = positive integer content times x^e P(x^2).
    coeff = [(-1)**((d-r)//2)*Q[r] for r in range(e, d+1, 2)]
    P = S.Poly.from_list(coeff[::-1], y, domain=S.ZZ).primitive()[1]
    return P, h

def variations(signs):
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_positive(p):
    # Primitive integer remainders with the signs of rational Sturm remainders.
    chain = [p, p.diff()]
    while chain[-1].degree() > 0:
        f, g = chain[-2:]
        r = f.prem(g)
        assert not r.is_zero
        if not (g.LC() < 0 and (f.degree()-g.degree()+1) % 2):
            r = -r
        chain.append(r.primitive()[1])
    v0 = variations([S.sign(q.terms()[-1][1]) for q in chain])
    vi = variations([S.sign(q.LC()) for q in chain])
    return v0, vi

def real_count(P, e):
    count, zero, data = e, e, []
    for f, m in P.sqf_list()[1]:
        if f.TC() == 0:
            f = f.exquo(S.Poly(y, y, domain=S.ZZ))
            count += 2*m
            zero += 2*m
        if f.degree():
            v0, vi = sturm_positive(f)
            count += 2*m*(v0-vi)
            data.append((f.degree(), m, v0, vi))
    return count, zero, data

start = monotonic()
for n in range(5, 36):
    A, ha = rotated(n, n)
    B, hb = rotated(n-1, n)
    ca, za, sa = real_count(A, 0)
    cb, zb, sb = real_count(B, 1)
    print("n", n, "real counts", (ca, cb), "Sturm (degree,m,V(0+),V(+inf))", sa, sb, flush=True)
    if (ca, cb) != (2*n, 2*n-1):
        print("OFF-LINE ROOT CERTIFICATE: h* ascending", ha, hb)
        break

    # Disjoint rational isolators in y=x^2; each carries both multiplicities.
    isol = S.intervals([A.as_expr(), B.as_expr()], inf=0, strict=True)
    pos = [(iv, (labels.get(0, 0), labels.get(1, 0)))
           for iv, labels in isol if iv != (0, 0)]
    groups = [m for _, m in reversed(pos)] + [(za, zb)] + [m for _, m in pos]
    ranks = [[i for i, m in enumerate(groups) for _ in range(m[j])] for j in (0, 1)]
    t, s = ranks
    assert len(t) == ca and len(s) == cb
    bad = [i+1 for i in range(cb) if not t[i] <= s[i] <= t[i+1]]
    print("  interlaces", not bad, "strict", all(t[i] < s[i] < t[i+1] for i in range(cb)), flush=True)
    if n == 5 or bad:
        print("  positive y isolators (interval,(full,deleted))", pos, "x=0 multiplicities", (za, zb))
    if bad:
        print("ORDER FAILURE at 1-based indices", bad, "h* ascending", ha, hb)
        break
    if monotonic() - start > 240:
        break
```
