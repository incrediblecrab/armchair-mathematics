```python
from fractions import Fraction as F

# Can a small mixed array be repaired by a small change of its left vector?
# Interpolate v^s from the orbit of t^s with the terminal carry first discarded,
# then restore that carry as an operator on an arbitrary unit tail h.
def interpolate(L, s):
    D = 3**s
    eps = [F(1, 2**(2*3**j)) for j in range(L, L+s)]
    A = [[F(0)]*D for _ in range(D)]
    B = [[F(0)]*D for _ in range(D)]
    for n in range(D):
        for i in range(D):
            u, k, carry, w = i, n, 0, F(1)
            for e in eps:
                digit, steps = u % 3, k % 3 + carry
                if any((digit+r) % 3 == 1 for r in range(steps)):
                    w = -w
                carry = (digit+steps)//3
                if carry:
                    w *= e
                u, k = u//3, k//3
            assert carry == (i+n)//D
            (B if carry else A)[(i+n) % D][n] = w
    v = [(-1)**sum((i//3**j) % 3 == 1 for j in range(s)) for i in range(D)]
    c = []
    for i, row in enumerate(A):
        assert abs(row[i]) == 1 and not any(row[i+1:])
        c.append((v[i]-sum(row[j]*c[j] for j in range(i)))/row[i])
    assert [sum(a*b for a,b in zip(row,c)) for row in A] == v
    cost = sum(map(abs,c))
    # Actual interpolation error is (B c)/sqrt(D) tensored with X_tail h.
    err2 = sum(sum(a*b for a,b in zip(row,c))**2 for row in B)/D
    assert cost <= 2**D-1 and err2 <= (eps[-1]*cost)**2
    if L >= 1:
        assert err2 < F(1, 4**D)
    return cost, err2

for L in (0,1):
    for s in (1,2,3):
        cost, err2 = interpolate(L,s)
        print(f"L={L} s={s}: coefficient l1={float(cost):.6g}; "
              f"wrapped interpolation error <= {float(err2)**0.5:.6g}")
```
