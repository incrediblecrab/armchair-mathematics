```python
from fractions import Fraction as Q
from functools import cache
from math import factorial, prod

# H(d) = [x^d] (sum x_i)^2 F_{g,n}, with genus forced by degree.
# Liu-Xu recursion:
# (2g+n-1) H_g = S^3 H_{g-1}/12 + S sum_{unordered I|J,h} H_h(I) H_{g-h}(J).
def dec(d, i):
    return tuple(sorted(d[:i] + (d[i] - 1,) + d[i+1:]))

@cache
def raised(r, d):
    if r == 0:
        return H(d)
    return sum((raised(r-1, dec(d, i)) for i in range(len(d)) if d[i]), Q(0))

@cache
def split(d):
    n = len(d)
    result = Q(0)
    for mask in range(1, (1 << n) - 1, 2):  # first label is on the left
        left = tuple(x for i, x in enumerate(d) if mask >> i & 1)
        if (sum(left) - len(left) + 1) % 3:
            continue
        right = tuple(x for i, x in enumerate(d) if not (mask >> i & 1))
        result += H(left) * H(right)
    return result

@cache
def H(d):
    n = len(d)
    g, rem = divmod(sum(d) - n + 1, 3)
    if g < 0 or rem:
        return Q(0)
    if n == 1:
        return Q(1, 24**g * factorial(g))
    if g == 0:
        return Q(factorial(n-1), prod(factorial(i) for i in d))
    sep = sum((split(dec(d, i)) for i in range(n) if d[i]), Q(0))
    return (raised(3, d) / 12 + sep) / (2*g + n - 1)

@cache
def integral(d):
    # Recover [x^d] F from [x^(d+2e_last)] H.
    # Every subtraction strictly increases the largest exponent.
    n = len(d)
    t = d[:-1] + (d[-1]+2,)
    v = H(t)
    for i in range(n-1):
        for j in range(i, n):
            u = list(t)
            u[i] -= 1
            u[j] -= 1
            if min(u) >= 0:
                v -= (1 if i == j else 2) * integral(tuple(sorted(u)))
    return v

def residue(q):
    return q.numerator * pow(q.denominator, -1, 17) % 17

def tuples(total, n, lo):
    if n == 1:
        if total >= lo:
            yield (total,)
        return
    for a in range(lo, total//n + 1):
        for tail in tuples(total-a, n-1, a):
            yield (a,) + tail

assert integral((2, 3)) == Q(29, 5760)
assert residue(17 * integral((11, 12))) == 4

for n in (2, 3, 4, 5):
    tested = 0
    for d in tuples(69+n, n, 8):
        tested += 1
        q = integral(d)
        r = residue(17**3 * q)
        if r:
            print("GENUS 24 WITNESS:", d)
            print("integral =", q)
            print("denominator / 17^3 =", q.denominator // 17**3)
            print("17^3 * integral mod 17 =", r)
            raise SystemExit
    print("n =", n, "exceptional tuples tested =", tested, "all zero", flush=True)
```
