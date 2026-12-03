```python
from fractions import Fraction as F
from math import gcd

fields = (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32)
threshold = F(89, 325)

def coefficients(q, N):
    # With r=-1/q and P_h=prod_{i=1}^h(1-r^i), stripping the first
    # column of a no-part-1 partition gives
    # B/L = sum_h z^(2h) q^(-2h^2)/P_h * prod_{i>h}(1+z*r^i).
    T, U = [1], [1]
    for j in range(1, N + 1):
        T.append(T[-1] * (q**j - (-1)**j))
        U.append(q**(j*(j-1)//2) * T[j])

    # Work with integer coefficients scaled in degree j by |U_j(q)|.
    choose = [[U[j] // (U[i]*U[j-i]) for i in range(j+1)]
              for j in range(N+1)]
    R = []
    for j in range(N+1):
        total = 0
        for h in range(j//2 + 1):
            k = j - 2*h
            den = q**(h*(3*h-1)//2 + h*k) * T[h] * T[k]
            term, rem = divmod(U[j], den)
            assert rem == 0
            total += (-1)**(h*k + k*(k+1)//2) * term
        R.append(total)

    # ell_j is the scaled [z^j] zR'/R.
    ell = [0]
    for j in range(1, N+1):
        ell.append(j*R[j] - sum(choose[j][i]*ell[i]*R[j-i]
                                for i in range(1, j)))

    m = q+1
    su_num = [0]*(N+1)
    for d in range(1, min(m, N)+1):
        if m % d:
            continue
        phi = sum(gcd(i, d) == 1 for i in range(1, d+1))
        # The character of order d kills log-derivative terms unless d|j.
        p = [1] + [0]*N
        for j in range(d, N+1, d):
            t = m*sum(choose[j][i]*ell[i]*p[j-i] for i in range(d, j+1, d))
            p[j], rem = divmod(t, j)
            assert rem == 0
        if d == 1:
            for j in range(1, N+1):
                p[j] += (U[j]//U[j-1])*p[j-1]  # multiply by 1/(1-z)
            unitary = [F(p[j], U[j]) for j in range(N+1)]
        for j in range(1, N+1):
            su_num[j] += phi*p[j]
    assert all(0 <= su_num[j] <= U[j] and su_num[j] % m == 0
               for j in range(1, N+1))
    return [F(su_num[j], U[j]) for j in range(N+1)], unitary

for q, n, expected in ((7, 4, F(24900091, 60505200)),
                       (2, 9, F(6794450988656011, 15388284309995520))):
    got = coefficients(q, n)[0][n]
    print("benchmark (q,n)", (q,n), got, "matches", got == expected, flush=True)
    assert got == expected

rows, multiples, tails = [], [], []
for q in fields:
    su, unitary = coefficients(q, 60)
    block = [(su[n], q, n) for n in range(2, 61)
             if (q,n) not in {(2,2), (2,3), (3,2)}]
    rows.extend(block)
    mult = [row for row in block if row[2] % (q+1) == 0]
    multiples.extend(mult)
    v, _, n = min(block)
    # On |z|=3/2, each character product has modulus <= M=3,000,000:
    # B(s)<=L(s), giving majorant prod_i ((1+s/q^i)/(1-s/q^i))^(q+1).
    # At q=2 split off i=1: <=7^3 exp(36/5); at q>=3 it is <=exp(12).
    # Relative to the trivial-character partial sum at degree 60, the
    # subsequent trivial terms cost <=3*M*s^-61, and q twists <=q*M*s^-61.
    tail_lower = unitary[60] - (q+3)*3000000*F(2,3)**61
    tails.append((tail_lower, q))
    print("q", q, "min n", n, "delta", str(v) if n < 12 else f">={int(v*10**6)}/10^6",
          "min multiple n", min(mult)[2], "n>=61 lower >=", int(10**6*tail_lower), "/10^6",
          flush=True)

print("tested", len(rows), "violations", sum(v<threshold for v,q,n in rows),
      "equalities", sum(v==threshold for v,q,n in rows))
v,q,n = min(rows)
print("global min (q,n)", (q,n), "delta", v, "gap", v-threshold)
v,q,n = min(multiples)
print("min for (q+1)|n: (q,n)", (q,n), "delta", v if n < 15 else F(int(10**9*v),10**9),
      "exact" if n < 15 else "rounded down")
t,q = min(tails)
print("weakest all-higher-rank bound: q", q, "delta >=", F(int(10**6*t), 10**6),
      "all tails excluded", t > threshold)
```
