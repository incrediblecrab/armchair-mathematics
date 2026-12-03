```python
from collections import Counter

def hooks(shape, r, j, k):
    arm = shape[r] - j
    leg = sum(w >= j for w in shape[r + 1:])
    return arm + k*(leg + 1), arm + 1 + k*leg

def strip(old, new, k):
    # Exponents of (1-q^h) in Bhattacharya (22).
    e = Counter()
    for r, w in enumerate(old):
        if w == new[r]:
            continue
        for j in range(1, w + 1):
            if sum(v >= j for v in old) != sum(v >= j for v in new):
                continue
            c, cp = hooks(old, r, j, k)
            C, Cp = hooks(new, r, j, k)
            e.update((c, Cp))
            e.subtract((cp, C))
    return e

def polynomial_sum(terms):
    # Clear one common denominator, sum in Z[q], then divide exactly.
    hs = sorted(set().union(*terms))
    low = {h: min(0, *(e[h] for e in terms)) for h in hs}
    out = []
    for e in terms:
        p = [1]
        for h in hs:
            for _ in range(e[h] - low[h]):
                p.extend([0]*h)
                for i in range(len(p)-1, h-1, -1):
                    p[i] -= p[i-h]
        if len(out) < len(p):
            out.extend([0]*(len(p)-len(out)))
        for i, x in enumerate(p):
            out[i] += x
    while out and out[-1] == 0:
        out.pop()
    for h in hs:
        for _ in range(-low[h]):
            for i in range(h, len(out)):
                out[i] += out[i-h]
            assert len(out) > h and not any(out[-h:]), ("inexact division", h)
            del out[-h:]
    return out

def monomial(m, k, a, b, c, base):
    assert a+b+c == 3*m
    mu = (2*m, m)
    terms = []
    for v in range(m+1):
        u = a+b-v
        if not (2*m >= u >= m >= v and u >= a >= v):
            continue
        eta = (u, v)
        e = base.copy()
        e.update(strip((a, 0), eta, k))
        e.update(strip(eta, mu, k))
        terms.append(e)
    assert terms
    p = polynomial_sum(terms)
    assert p[0] == len(terms)
    return p

totals = Counter()
print("m k | reciprocity degree | support endpoints | interior zeros | negatives | nondecreasing to center")
for m in range(3, 13):
    for k in (3, 4, 5):
        mu = (2*m, m)
        base = Counter(hooks(mu, r, j, k)[0]
                       for r, w in enumerate(mu) for j in range(1, w+1))
        base[1] -= 3*m
        D = sum(h*e for h, e in base.items())
        weights = [(m,m,m), (m+1,m,m-1), (m+1,m+1,m-2),
                   (m+2,m-1,m-1), (m+2,m,m-2)]
        M = [monomial(m, k, *w, base) for w in weights]
        assert M[0][0] == m+1
        assert all(len(p) == D+1 and p == p[::-1] for p in M)
        N = [a-2*b+c+d-e for a,b,c,d,e in zip(*M)]
        nz = [i for i, x in enumerate(N) if x]
        neg = [i for i, x in enumerate(N) if x < 0]
        bounds = (nz[0], nz[-1]) if nz else ()
        holes = bounds[1]-bounds[0]+1-len(nz) if nz else 0
        rising = all(N[i-1] <= N[i] for i in range(1, D//2+1))
        print(m, k, "|", D, "|", bounds, "|", holes, "|", len(neg), "|", rising)
        totals.update(cases=1, inspected=D+1, positive=sum(x>0 for x in N),
                      negative=len(neg), zero=N.count(0))
        if neg:
            d = neg[0]
            print("COUNTEREXAMPLE: mu, lambda, k, degree, five unsigned M, signed result, mirror:",
                  mu, (m,m,m), k, d, [p[d] for p in M], N[d], (D-d, N[D-d]))
        if nz and (m,k) in ((3,3), (12,5)):
            d = nz[0]
            print("First surviving degree, five unsigned M, result:",
                  d, [p[d] for p in M], N[d])
            print("First six surviving-range coefficients:", N[d:d+6],
                  "| central coefficient:", N[D//2])
print("Totals:", dict(totals))
```
