```python
import json
from itertools import product
from math import isqrt


def multiply(z, w):
    a, b = z
    c, d = w
    # alpha^2 = alpha - 3
    return a * c - 3 * b * d, a * d + b * c + b * d


def is_prime_element(z):
    a, b = z
    n = a * a + a * b + 3 * b * b
    if n <= 1:
        return False  # Zero is excluded, and norm-one elements are units.

    conjugate = (a + b, -b)

    def in_ideal(w):
        # w is in (z) iff w/z = w*conjugate(z)/n has integral coordinates.
        x, y = multiply(w, conjugate)
        return x % n == 0 and y % n == 0

    # Since n = z*conjugate(z) lies in (z), reducing both coordinates
    # modulo n reaches every class in O/(z), possibly more than once.
    nonzero = [w for w in product(range(n), repeat=2) if not in_ideal(w)]
    return all(not in_ideal(multiply(u, v)) for u in nonzero for v in nonzero)


def prime_count(center, A):
    x, y = center
    count = 0
    # For an offset (a,b), 4*N(a+b*alpha) = (2*a+b)^2 + 11*b^2.
    b_max = isqrt(4 * A // 11)
    for b in range(-b_max, b_max + 1):
        r = isqrt(4 * A - 11 * b * b)
        for a in range(-((r + b) // 2), (r - b) // 2 + 1):
            count += is_prime_element((x + a, y + b))
    return count


witness = json.loads('{"A": 3, "xi": {"a": 1, "b": 0}, "pi_xi": 5, "pi_0": 4}')
A = witness["A"]
xi = (witness["xi"]["a"], witness["xi"]["b"])
p_xi = prime_count(xi, A)
p_0 = prime_count((0, 0), A)
refutes = 0 < p_0 < p_xi
verdict = "refute" if refutes else "do not refute"
print(json.dumps({
    "refutes": refutes,
    "reason": f"The exact counts pi(xi,{A})={p_xi} and pi(0,{A})={p_0} {verdict} the conjecture."
}))
```
