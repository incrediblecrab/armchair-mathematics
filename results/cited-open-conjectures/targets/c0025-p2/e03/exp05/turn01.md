```python
from fractions import Fraction as F
from math import ceil, gcd, prod

target = F(89, 325)
N, R = 40, F(3, 2)

for q in (2, 3, 4, 5, 7):
    f = gcd(2, q - 1)
    t, b = (q - 1 - f) // 2, (q + 1 - f) // 2
    c = (q*q - q - 2*b) // 4
    L = F(f*q, q*q - 1) + F(t, q - 1)

    # A(u) = (1-u) sum_n delta_n u^n; k_j = j [u^j] log A.
    k, a, delta = [F(0)], [F(1)], [F(1)]
    for j in range(1, N + 1):
        x = q**j
        h = (F(f*x, x*x - 1) + F(t + 2*c*(j % 2 == 0), x - 1)
             + F(b, x - (-1)**j))
        k.append((-1)**(j - 1) * (L**j + F(b, (q + 1)**j)) - h)
        a.append(sum(k[i] * a[j-i] for i in range(1, j + 1)) / j)
        delta.append(delta[-1] + a[-1])

    if q == 3:
        assert delta[2] == F(31, 80)

    # h_j <= D/q^j. Majorize the exponential coefficientwise with
    # positive signs, then evaluate at R to bound sum_j |a_j| R^j.
    D = ceil(F(f*q*q, q*q - 1) + F((t + 2*c + b)*q, q - 1))
    M = (1 + L*R) * (1 + R/(q + 1))**b / (1 - R/q)**D
    err = M / R**(N + 1)
    # For every n>N, |delta_n - delta_N| <= err.
    tail_lower = F((10000 * (delta[N] - err)) // 1, 10000)
    tail_upper = F(ceil(10000 * (delta[N] + err)), 10000)

    start = 3 if q == 2 else 2
    low, rank = min((delta[n], n) for n in range(start, N + 1))
    order = q**(rank*rank) * prod(q**(2*i) - 1 for i in range(1, rank+1)) // f
    degree = (q**(2*rank) - 1)*(q**(2*rank-2) - 1) // ((q-1)*(q*q-1))
    count = low * order
    assert count.denominator == 1
    print(f"q={q}: first coefficients",
          [(n, str(delta[n])) for n in range(start, start+3)])
    print(f"  minimum through {N}: n={rank}, delta={low}, gap={low-target}, "
          f"derangements={count}/{order}, degree={degree}")
    print(f"  every n>{N}: {tail_lower} <= delta_n <= {tail_upper}; D={D}; "
          f"tail above finite minimum: {tail_lower > low}; "
          f"tail above target: {tail_lower > target}")
```
