```python
from fractions import Fraction
from itertools import combinations

# T[a,h,d] = 8^d * binom(a/4 - 1 + d + h, d).
T = {}
for a in (1, 2, 3):
    for h in range(-5, 6):
        row = [1]
        for d in range(20):
            value, rem = divmod(row[-1] * 2 * (a + 4*(d+h)), d+1)
            assert rem == 0
            row.append(value)
        T[a, h] = row

def det(M):
    n = len(M)
    sign, prev = 1, 1
    for k in range(n-1):
        if M[k][k] == 0:
            s = next((i for i in range(k+1, n) if M[i][k]), None)
            if s is None:
                return 0
            M[s], M[k] = M[k], M[s]
            sign = -sign
        top = M[k]
        pivot = top[k]
        for i in range(k+1, n):
            r = M[i]
            v = r[k]
            for j in range(k+1, n):
                r[j] = (pivot*r[j] - v*top[j]) // prev
        prev = pivot
    return sign*M[-1][-1]

def scaled(rho, sigma, a):
    assert len(rho) == len(sigma)+1
    cols = sigma + (0,)
    return det([[T[a, i-j][r-s] if r >= s else 0
                 for j, s in enumerate(cols)] for i, r in enumerate(rho)])

# Check the rational determinants against strict-chain counts computed
# directly from shifted cells, once for each determinant dimension.
def check(rho, sigma):
    cells = [(i, i+k) for i, r in enumerate(rho)
             for k in range((sigma+(0,))[i], r)]
    m = len(cells)
    pred = [sum(1 << z for z, (u,v) in enumerate(cells)
                if (u == i and v < j) or (v == j and u < i))
            for i,j in cells]
    ideals = [I for I in range(1 << m)
              if all(not (I >> z & 1) or p & I == p for z,p in enumerate(pred))]
    subs = [[j for j,J in enumerate(ideals[:i]) if J & I == J]
            for i,I in enumerate(ideals)]
    f = [int(I == 0) for I in ideals]
    counts = [f[-1]]
    for k in range(m):
        f = [sum(f[j] for j in js) for js in subs]
        counts.append(f[-1])
    for a in (1, 2, 3):
        q = Fraction(a,4)
        weight, value = Fraction(1), Fraction(counts[0])
        for k in range(1, m+1):
            weight *= (q-k+1)/k
            value += counts[k]*weight
        assert scaled(rho, sigma, a) == 8**m * value

check((12,9,7,5,2), (11,8,6,3))
check((16,15,11,8,6,3), (16,14,10,7,4))

results = {}
overshoots = []
for N in (16, 18, 20):
    mu = (N-5, N-8, 6, 3)
    candidates = []
    for nu in combinations(range(N, 0, -1), 5):
        if (all(s <= r for s,r in zip(mu, nu)) and
            all(s <= r for s,r in zip(nu, (N,N-1)+mu))):
            candidates.append((nu, [scaled(nu, mu, a) for a in (1,2,3)]))

    for b in (1,2,3,4):
        lam = (N,N-b)+mu
        totals = [0,0,0]
        nterms = 0
        for nu, lower in candidates:
            if nu[1] > N-b:
                continue
            nterms += 1
            for i,a in enumerate((1,2,3)):
                totals[i] += lower[i]*scaled(lam, nu, 4-a)
        denom = 8**(sum(lam)-sum(mu))
        vals = [Fraction(z,denom) for z in totals]
        for a,v in enumerate(vals,1):
            key = (N,b,Fraction(a,4))
            results[key] = v
            if v > 1:
                overshoots.append((key,v))
        print("N,b,terms:", N,b,nterms, " subtotals at 1/4,1/2,3/4:",
              *(str(v) for v in vals), " approx:", *(f"{float(v):.8f}" for v in vals),
              flush=True)

best = max(results.values())
print("MAX:", best, "at", [k for k,v in results.items() if v == best])
print("OVERSHOOTS:", overshoots)
```
