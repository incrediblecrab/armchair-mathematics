```python
from math import comb, factorial, prod

# Revisit only m=2,...,7, where the rectangular bound was inconclusive.
# U_r(t) counts LIS <= r. Young-lattice branching and Cauchy-Schwarz give
# U_r(s+1) <= r^2 U_r(s): each shape has at most r parents and r children.
def prefix_counts(t, rmax):
    fac = [factorial(i) for i in range(t + rmax)]
    by_length = [0] * (rmax + 1)

    def visit(left, cap, rows):
        if left == 0:
            r = len(rows)
            x = [v + r - i - 1 for i, v in enumerate(rows)]
            vand = prod(x[i] - x[j] for j in range(r) for i in range(j))
            f, rem = divmod(fac[t] * vand, prod(fac[v] for v in x))
            assert rem == 0
            by_length[r] += f*f
        elif len(rows) < rmax:
            slots = rmax - len(rows)
            for v in range((left + slots - 1)//slots, min(left, cap) + 1):
                visit(left-v, v, rows + (v,))

    visit(t, t, ())
    u = [sum(by_length[:r+1]) for r in range(rmax+1)]
    assert u[1] == 1 and u[2] == comb(2*t, t)//(t+1)
    return u

prefix = {32: prefix_counts(32, 3), 64: prefix_counts(64, 8)}
print("m n t floor(log2(refined_bound)) refined_bound>=3")
for m in range(2, 8):
    h, n = m**4, m**5
    t = min(n, 64)
    u = prefix[t]
    f, rem = divmod(factorial(n) * prod(factorial(i) for i in range(m)),
                    prod(factorial(h+i) for i in range(m)))
    assert rem == 0
    num = f**4
    den = u[m-1]*u[m+1]*(m*m-1)**(2*(n-t))
    e = num.bit_length() - den.bit_length()
    if (num << max(0, -e)) < (den << max(0, e)):
        e -= 1
    print(m, n, t, e, num >= 3*den)
```
