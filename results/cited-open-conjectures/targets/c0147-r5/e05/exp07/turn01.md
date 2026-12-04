```python
from functools import cache, reduce
from itertools import product
from collections import Counter
import sympy as sp

def experiment(k):
    mu = (2*k+1, k+2, k-1, 2)
    nu = tuple(sum(r >= j for r in mu) for j in range(1, mu[0]+1))
    n = sum(mu)

    def cells(shape):
        for i, row in enumerate(shape):
            for j in range(1, row+1):
                yield i, j, row-j, sum(r >= j for r in shape[i+1:])

    D = sum(a + k*(l+1) - 1 for _, _, a, l in cells(mu))
    L = D + 4
    one = (1,) + (0,)*L
    zero = (0,)*(L+1)

    # Exact arithmetic modulo q^(L+1); each denominator has constant term 1.
    def weight(vec, shift, factors):
        if vec == zero or shift > L:
            return zero
        v = [0]*shift + list(vec[:L+1-shift])
        for e, h in factors:
            assert e > 0
            for _ in range(abs(h)):
                if h > 0:
                    for d in range(L, e-1, -1):
                        v[d] -= v[d-e]
                else:
                    for d in range(e, L+1):
                        v[d] += v[d-e]
        return tuple(v)

    @cache
    def principal(shape):
        # P_shape(1,q,...,q^(k-1); q^k,q) by principal specialization.
        if len(shape) > k:
            return zero
        f = Counter()
        shift = 0
        for i, j, a, l in cells(shape):
            shift += i
            f[k*j-i] += 1
            f[k*a+l+1] -= 1
        return weight(one, shift, f.items())

    @cache
    def strips(big):
        ranges = [range(b, a+1) for a, b in zip(big, big[1:]+(0,))]
        return tuple((tuple(x for x in row if x), sum(big)-sum(row))
                     for row in product(*ranges))

    @cache
    def psi(big, small):
        # Horizontal-strip branching: product of b_small/b_big in R minus C.
        old = small + (0,)*(len(big)-len(small))
        changed = {j for a, b in zip(old, big) for j in range(a+1, b+1)}
        f = Counter()
        for i, (a, b) in enumerate(zip(old, big)):
            if a == b:
                continue
            for j in range(1, a+1):
                if j in changed:
                    continue
                l = sum(r >= j for r in big[i+1:])
                f[k*(a-j)+l+1] += 1
                f[k*(a-j+1)+l] -= 1
                f[k*(b-j)+l+1] -= 1
                f[k*(b-j+1)+l] += 1
        return tuple((e,h) for e,h in f.items() if h)

    @cache
    def extract(shape, m, u, v):
        if min(u,v) < 0 or u+v > sum(shape) or len(shape) > m:
            return zero
        if m <= 2*k and v:
            return zero
        if m == k:
            return principal(shape) if u == 0 else zero
        is_v = m > 2*k
        need = v if is_v else u
        pos = (m-1) % k
        out = [0]*(L+1)
        for small, h in strips(shape):
            if h > need or (pos == 0 and h != need) or len(small) >= m:
                continue
            child = extract(small, m-1, u if is_v else u-h, v-h if is_v else v)
            if child != zero:
                term = weight(child, pos*h, psi(shape, small))
                for d, c in enumerate(term):
                    out[d] += c
        return tuple(out)

    norm = Counter(k*a+l+1 for _,_,a,l in cells(nu))
    norm[1] -= n
    targets = [(k+2,3,1), (k+1,3,-1), (k+1,2,1),
               (k+3,2,-1), (k+3,1,1), (k+2,1,-1)]
    x = sp.symbols("q")
    polys = []
    print("k, mu, mu', nominal degree:", k, mu, nu, D)
    print("signed terms: (u,v,sign), signed value at 1, signed central coefficient")
    for u,v,sgn in targets:
        a = weight(extract(nu, 3*k, u, v), 0, norm.items())
        # Inversion of the k-letter geometric alphabet contributes (k-1)n
        # to the reciprocal degree in addition to the normalized cell product.
        assert not any(a[D+1:]) and a[:D+1] == a[D::-1]
        print((u,v,sgn), sgn*sum(a), sgn*a[D//2])
        polys.append(sp.Poly.from_list([sgn*t for t in a[D::-1]], x, domain=sp.ZZ))

    G = reduce(lambda a,b: a.gcd(b), polys)
    cyclo = {sp.cyclotomic_poly(i, x, polys=True).as_expr(): i
             for i in range(1,D+2)}
    c, fac = G.factor_list()
    print("common G: constant, (factor,power); Phi means cyclotomic")
    print(c, [(("Phi"+str(cyclo[f.as_expr()]) if f.as_expr() in cyclo else str(f.as_expr())), h)
              for f,h in fac])
    print("six exact signed terms divided by G, in target order:")
    print([str(p.exquo(G).as_expr()) for p in polys])
    F = sum(polys[1:], polys[0])
    a = [int(F.nth(d)) for d in range(D+1)]
    nz = [d for d,t in enumerate(a) if t]
    neg = [(d,t) for d,t in enumerate(a) if t < 0]
    print("F/G =", F.exquo(G).as_expr())
    print("support endpoints:", (min(nz),max(nz)) if nz else None)
    print("positive, zero, negative counts:", sum(t>0 for t in a), a.count(0), len(neg))
    print("negative coefficients:", neg)
    print("F(1), central coefficient:", sum(a), a[D//2])

experiment(3)
```
