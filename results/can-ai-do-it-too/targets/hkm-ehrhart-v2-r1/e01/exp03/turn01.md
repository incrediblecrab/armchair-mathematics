```python
from math import comb, prod, lcm
from fractions import Fraction
from itertools import accumulate

def mass_tables(n, S):
    # A[a][p][q]: append one zero, positive, or negative coordinate.
    A = [[[int(p == q == 0) for q in range(S+1)] for p in range(S+1)]]
    for a in range(1, n+1):
        old = A[-1]
        new = []
        col = [0]*(S+1)
        for p in range(S+1):
            row = []
            left = 0
            for q, v in enumerate(old[p]):
                row.append(v + left + col[q])
                left += v
                col[q] += v
            new.append(row)
        A.append(new)
    return A

def loss_values(A, n, a, S):
    delta = [0]*(S+2)
    for T in range(1, S+1):
        for p in range(1, T+1):
            for q in range(T+1-p, T+1):
                w = A[a][p][q] * A[n-a][T-p][T-q]
                # This vector is excluded for precisely T <= s < p+q.
                delta[T] += w
                delta[min(S+1, p+q)] -= w
    return list(accumulate(delta))[:S+1]

def interpolator(m, e):
    # H(s) = (2s+1)^e V((2s+1)^2); return integer coefficients of L*V.
    nodes = [(2*s+1)**2 for s in range(m+1)]
    den = [(2*i+1)**e * prod(x-z for z in nodes if z != x)
           for i, x in enumerate(nodes)]
    L = lcm(*map(abs, den))
    basis = []
    for x, b in zip(nodes, den):
        f = [L//b]
        for z in nodes:
            if z != x:
                f = [v-z*w for v, w in zip([0]+f, f+[0])]
        basis.append(f)
    def transform(vals):
        c = [sum(w*v for w, v in zip(column, vals))
             for column in zip(*basis)]
        for s, v in enumerate(vals):  # includes two unused interpolation nodes
            y = 2*s+1
            assert y**e * sum(b*y**(2*j) for j, b in enumerate(c)) == L*v
        return c
    return L, transform

def optimum(n, weights):
    # States keep exact total size, capped part count, and whether a part >=3 occurs.
    dp = [{} for _ in range(n+1)]
    dp[0][0, False] = (0, ())
    for t in range(n):
        for (k, big), (value, parts) in dp[t].items():
            for a in range(1, min(n-2, n-t)+1):
                key = (min(3, k+1), big or a >= 3)
                dest = dp[t+a]
                v = value + weights[a]
                if key not in dest or v > dest[key][0]:
                    dest[key] = (v, parts+(a,))
    v, parts = dp[n][3, True]
    assert sum(parts) == n and len(parts) >= 3 and max(parts) >= 3
    assert sum(weights[a] for a in parts) == v
    return v, tuple(sorted(parts, reverse=True))

def run(n):
    d = n-1
    m, e = divmod(d, 2)
    S = m+2
    A = mass_tables(n, S)
    full = list(accumulate(A[n][T][T] for T in range(S+1)))
    assert full == [sum(comb(d,k)**2 * comb(s+d-k,d)
                        for k in range(min(s,d)+1)) for s in range(S+1)]
    L, transform = interpolator(m, e)
    base = transform(full)
    losses = {}
    for a in range(1, n-1):
        vals = loss_values(A, n, a, S)
        assert vals[0] == 0 and vals[1] == a*(a-1)
        losses[a] = transform(vals)
    # Independent counting control: removing one (n-1)-clique leaves a star.
    star_loss = loss_values(A, n, n-1, S)
    assert all(full[s]-star_loss[s] ==
               sum(2**k*comb(d,k)*comb(s,k) for k in range(min(s,d)+1))
               for s in range(S+1))

    results = []
    for j in range(m+1):
        v, parts = optimum(n, {a: c[j] for a,c in losses.items()})
        b = base[j]-v
        assert base[j] > 0
        # Q is in the normalization H(x-1/2)=x^e Q(x^2).
        coeff = Fraction(b * 2**(e+2*j), L)
        results.append((Fraction(b, base[j]), j, parts, coeff))

    counts = [1]+[0]*n
    for a in range(1, n+1):
        for t in range(a, n+1):
            counts[t] += counts[t-a]
    admissible = counts[n]-2*(n//2+1)
    neg = [j for r,j,p,c in results if c < 0]
    zero = [j for r,j,p,c in results if c == 0]
    print(f"N={n} partitions={admissible} indices=0..{m} negative={neg} zero={zero}")
    ratio, j, parts, coeff = min(results)
    print(f"  smallest ratio to same clique coefficient: {ratio}; j={j}; parts={parts}; coefficient={coeff}")
    print(f"  minimizers at j=0 and j={m}: {results[0][2]}, {results[-1][2]}")
    if neg and neg[0] != j:
        _, j, parts, coeff = results[neg[0]]
        print(f"  first negative: j={j}; parts={parts}; coefficient={coeff}")

for n in (19, 24, 31, 40, 49, 60):
    run(n)
```
