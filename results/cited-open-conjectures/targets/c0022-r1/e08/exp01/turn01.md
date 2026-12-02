```python
from collections import Counter
import json
import tempfile

def arrays(d, k):
    if d % 2 == 0 and k % 2:
        return
    m = (d + 1) // 2
    def extend(c, layers):
        if len(c) == m:
            if d % 2:
                yield c, layers, 2 * sum(layers)
            else:
                middle, rem = divmod(layers[-1] * (k - c[-1]), k // 2)
                if rem == 0:
                    yield c, layers, 2 * sum(layers) + middle
            return
        edges = layers[-1] * (k - c[-1])
        for h in range(c[-1], k // 2 + 1):
            size, rem = divmod(edges, h)
            if rem == 0:
                yield from extend(c + (h,), layers + (size,))
    yield from extend((0, 1), (1, k))

def examine(d, k, c, layers, n):
    m = len(c)
    b = tuple(k - h for h in c)
    w = tuple(c[j] * b[j-1] for j in range(1, m))
    shift = b[-1] if d % 2 else 0
    prod = [1]
    for v in b[:-1]:
        prod.append(prod[-1] * v)

    # Largest eigenvalue of the reversal-odd block. Its eigenvector
    # extends to the full Jacobi chain with exactly one sign change.
    def bracket(q):
        wq = [v*q*q for v in w]
        def side(t):
            a, z = 1, t
            for v in wq[:-1]:
                if z <= 0:
                    return -1
                a, z = z, t*z - v*a
            if z <= 0:
                return -1
            f = (t + shift*q)*z - wq[-1]*a
            return (f > 0) - (f < 0)
        l, h = 0, k*q
        while h-l > 1:
            t = (l+h)//2
            s = side(t)
            if s > 0:
                h = t
            elif s < 0:
                l = t
            else:
                l = h = t
                break
        def principal(t):
            p = [1, t]
            for v in wq[:-1]:
                p.append(t*p[-1] - v*p[-2])
            return p
        return l, h, principal(l), principal(h)

    def is_zero(r, j, l, h, q):
        import sympy as sp
        t = sp.Symbol('t')
        p = [sp.Poly(1,t), sp.Poly(t,t)]
        for v in w[:-1]:
            p.append(p[1]*p[-1] - v*p[-2])
        f = (p[1]+shift)*p[-1] - w[-1]*p[-2]
        i = d-r
        if j == d:
            g = (2*i*i-d*d)*prod[r] - d*d*p[r]
        else:
            g = i*i*(k+p[1])*prod[r] - j*j*k*(prod[r]+p[r])
        common = sp.gcd(f, g)
        return common.degree() > 0 and common.count_roots(
            sp.Rational(l,q), sp.Rational(h,q)) != 0

    q = 1 << 12
    zeros = set()
    while True:
        l, h, pl, ph = bracket(q)
        if min(pl) <= 0:
            q *= q
            continue
        # All proper principal polynomials are increasing on this
        # interval: l/q exceeds the largest root of each of them.
        den = [v*q**r for r,v in enumerate(prod)]
        signs = {}
        for r in range(1, m):
            i, e = d-r, den[r]
            for j in ((d,) if r == 1 else (d-1,d)):
                if (r,j) in zeros:
                    signs[r,j] = 0
                    continue
                if j == d:
                    lo = 2*i*i*e - d*d*(e+ph[r])
                    hi = 2*i*i*e - d*d*(e+pl[r])
                else:
                    lo = i*i*(k*q+l)*e - j*j*k*q*(e+ph[r])
                    hi = i*i*(k*q+h)*e - j*j*k*q*(e+pl[r])
                if lo > 0:
                    signs[r,j] = 1
                elif hi < 0:
                    signs[r,j] = -1
                elif lo == hi == 0:
                    signs[r,j] = 0
                elif q.bit_length() >= 48 and is_zero(r,j,l,h,q):
                    zeros.add((r,j))
                    signs[r,j] = 0
        if len(signs) == 2*m-3:
            break
        q *= q

    pairs = [(signs[r,d-1], signs[r,d]) for r in range(2,m)]
    wins = [d-r for r in range(2,m) if pairs[r-2] == (1,1)]
    if not wins:
        return signs[1,d], pairs, None

    # An interval with no integer rules out the first multiplicity.
    # Reflection doubles the squared norm; the even middle cosine is 0.
    while True:
        e = den[-1]
        def norm(p):
            return 2*sum(a*(v*(e//z))**2 for a,v,z in zip(layers,p,den))
        num, small, large = n*e*e, norm(pl), norm(ph)
        mlo, mhi = (num+large-1)//large, num//small
        if mlo > mhi or l == h or q.bit_length() >= 64:
            return signs[1,d], pairs, (wins, l, h, q, mlo, mhi)
        q *= q
        l,h,pl,ph = bracket(q)
        den = [v*q**r for r,v in enumerate(prod)]

out = tempfile.NamedTemporaryFile(mode='w', prefix='reflected-array-survivors-',
                                  suffix='.jsonl', delete=False)
print("File for any unresolved first multiplicities:", out.name, flush=True)
for d in range(9,17):
    counts, paircounts, endpoints = Counter(), Counter(), Counter()
    sample = None
    for k in range(2, {9:10, 10:16}.get(d,32) + 1):
        for c,layers,n in arrays(d,k):
            end, pairs, winner = examine(d,k,c,layers,n)
            counts['arrays'] += 1
            endpoints[end] += 1
            paircounts.update(pairs)
            if winner is not None:
                wins,l,h,q,mlo,mhi = winner
                counts['winning_arrays'] += 1
                if sample is None:
                    sample = (k,c,wins,(l,h,q),(mlo,mhi))
                if mlo <= mhi:
                    counts['unresolved_or_integral_m1'] += 1
                    print(json.dumps([d,k,c,layers,n,winner]), file=out)
    out.flush()
    print("d",d,dict(counts),"D(d-1,d)",dict(sorted(endpoints.items())),
          "sign pairs",dict(sorted(paircounts.items())),"first win",sample,flush=True)
out.close()
```
