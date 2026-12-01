```python
from math import comb, factorial
from sympy import Poly, ZZ, oo, symbols
from sympy.polys.euclidtools import dup_discriminant

z = symbols("z")

def endpoints(r, q):
    G = [[1]]
    for n in range(1, r):
        a = G[-1]
        G.append([1] + [a[k-1] + q**k*a[k] for k in range(1, n)] + [1])

    upper = [[1]]
    def solve(d, counts):
        p = [0]*d + [(-1)**d]
        for k in range(d):
            scale = (-1)**(d-k+1)*counts[k]
            for j, a in enumerate(upper[k]):
                v = scale*a
                for i in range(j, j+d-k+1):
                    p[i] += v
        assert p.pop() == 0 and p == p[::-1]
        return p

    for d in range(1, r):
        upper.append(solve(d, G[d]))

    def gamma(h):
        row = G[r-2] + [0]
        counts = [1] + [q**(2*k)*row[k] + h*q**(k-1)*row[k-1]
                        for k in range(1, r)]
        p = solve(r, counts)
        g = []
        for j in range((r-1)//2+1):
            a = p[j]
            g.append(a)
            for i in range(r-2*j):
                p[i+j] -= a*comb(r-1-2*j, i)
        assert not any(p)
        return g
    return gamma(2), gamma(q+1)

def lagrange_weights(K):
    # Rows are K! times the Lagrange basis on 0,...,K, in ascending powers.
    rows = []
    for j in range(K+1):
        p = [(-1)**(K-j)*comb(K, j)]
        for t in range(K+1):
            if t != j:
                p = [a-t*b for a,b in zip([0]+p, p+[0])]
        rows.append(p)
    return list(zip(*rows))

def power_certificate(values):
    # Exact sign test on every power coefficient of f(s), from f(0),...,f(D).
    a = values[:]
    diffs = []
    while a:
        diffs.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    while diffs and diffs[-1] == 0:
        diffs.pop()
    if not diffs:
        return -1, True
    D = len(diffs)-1
    # f(s)=sum_i diffs[i]*binom(s,i). Each binomial basis polynomial
    # has coefficient l1 norm 1. Pack D!*f into provably unambiguous digits.
    bound = factorial(D)*sum(map(abs, diffs))
    w = (bound.bit_length()+2+7)//8
    bits = 8*w
    packed = diffs[D]
    fac = 1
    for i in range(D-1, -1, -1):
        fac *= i+1
        packed = (packed << bits) - i*packed + fac*diffs[i]
    if packed < 0:
        return D, False
    raw = packed.to_bytes(w*(D+1), "little")
    return D, all(b < 128 for b in raw[w-1::w])

for r in range(9, 15):
    m = (r-1)//2
    K = 2*m-2
    W = lagrange_weights(K)
    # Each gamma coefficient has q-degree <= binom(r,2): a transition
    # d -> k adds at most k(d-k) to the bound binom(k,2).
    D = K*comb(r, 2)
    cols = [[] for _ in range(K+1 + 2*(m+1))]
    for s in range(D+1):
        L, R = endpoints(r, 2+s)
        if s == 0:
            base = Poly.from_list(L[::-1], z, domain=ZZ)
            roots = base.count_roots(-oo, 0)
            base_gamma = L[:]
        vals = []
        for u in range(K+1):
            p = [ZZ(a+u*b) for a,b in zip(L[::-1], R[::-1])]
            vals.append(int(dup_discriminant(p, ZZ)))
        res = [sum(a*b for a,b in zip(row, vals)) for row in W]
        for col, v in zip(cols, res+L+R):
            col.append(v)
    cert = [power_certificate(col) for col in cols]
    bad = [i for i,(_,ok) in enumerate(cert) if not ok]
    positive_constants = all(col[0] > 0 for col in cols)
    print("rank", r, "base negative roots", roots, "/", m,
          "base gamma", base_gamma, flush=True)
    print("degrees in q-2 of discriminant columns", [d for d,_ in cert[:K+1]],
          "columns with a negative coefficient", bad,
          "all column constants positive", positive_constants,
          "certified for every q>=2 and 2<=h<=q+1:",
          not bad and positive_constants and roots == m, flush=True)
```
