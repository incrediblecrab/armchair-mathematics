```python
from math import comb, factorial
from sympy import primerange

def minkowski(g):
    t = 1
    for q in map(int, primerange(2, 2*g + 2)):
        k = 2*g // (q-1)
        while k:
            t *= q**k
            k //= q
    return t

def exact_div(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q

def times_linear(v, m):
    return [m*a + b for a, b in zip(v + [0], [0] + v)]

def over_linear(v, m):
    w = v.copy()
    for i in range(len(w)-1, 0, -1):
        w[i-1] -= m*w[i]
    assert w[0] == 0
    return w[1:]

def vp(a, p):
    assert a
    k = 0
    while a % p == 0:
        a //= p
        k += 1
    return k

def test(G, p):
    T = [minkowski(g) for g in range(G+1)]
    ratio = [[exact_div(T[g], T[h]*T[g-h]) for h in range(g+1)]
             for g in range(G+1)]

    # X[m][g] = T[ g ] (x+m)^2 F_g(x,1^m), ascending coefficients.
    # U[n][g] = the same scaled S^2 F_g evaluated at n ones.
    X = [[[0]*(3*g) + [exact_div(T[g], 24**g * factorial(g))]
          for g in range(G+1)]]
    U = {1: [sum(v) for v in X[0]]}

    for m in range(1, p+1):
        row = []
        for g in range(G+1):
            splits = [0]*(3*g + m)
            for j in range(m):
                mult = comb(m, j)
                for h, v in enumerate(X[j][:g+1]):
                    c = mult * ratio[g][h] * U[m-j][g-h]
                    for i, a in enumerate(v):
                        splits[i] += c*a
            num = times_linear(splits, m)
            if g:
                lower = row[g-1]
                for _ in range(3):
                    lower = times_linear(lower, m)
                c = exact_div(T[g], 12*T[g-1])
                num = [a + c*b for a, b in zip(num, lower, strict=True)]
            row.append([exact_div(a, 2*g+m) for a in num])
        assert row[0] == [comb(m,i)*m**(m-i) for i in range(m+1)]
        X.append(row)
        U[m+1] = [sum(v) for v in row]

    assert over_linear(over_linear(X[1][1], 1), 1) == [1, 1, 1]
    f = over_linear(over_linear(X[p][G], p), p)
    d = 3*G+p-2
    assert len(f) == d+1 and f[-1] == exact_div(T[G], 24**G*factorial(G))
    assert vp(T[G], p) == p+1
    unit = exact_div(T[G], p**(p+1))
    invunit = pow(unit, -1, p)
    residues = [c*invunit % p for c in f]
    pairs = [(d-p*b, b) for b in range((d-2)//p, 1, -1)]
    print("g,p =", (G,p), "outer divisor =", 2*G+p)
    print("(a,b,p^(p+1)<tau_b^p tau_a> mod p):",
          [(a,b,residues[a]) for a,b in pairs])
    print("Nonzero scaled coefficients in the entire specialization:",
          [(i,r) for i,r in enumerate(residues) if r])
    print("Maximum p-denominator exponent in the specialization:",
          max(0, p+1-min(vp(c,p) for c in f if c)), flush=True)

for G,p in [(21,7), (55,11)]:
    test(G,p)
```
