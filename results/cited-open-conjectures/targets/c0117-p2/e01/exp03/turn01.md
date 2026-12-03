```python
from math import factorial, prod
from sympy import Poly, QQ, Rational, symbols, ceiling, floor

m = symbols("m")
X = Poly(m, m, domain=QQ)
one = Poly(1, m, domain=QQ)
zero = Poly(0, m, domain=QQ)

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for tail in partitions(n-k, k):
            yield (k,) + tail

def dimension(shape):
    hooks = prod(
        width-col + sum(w > col for w in shape[row+1:])
        for row, width in enumerate(shape) for col in range(width)
    )
    q, rem = divmod(factorial(sum(shape)), hooks)
    assert rem == 0
    return q

# Interpolate A_j from exact Robinson-Schensted counts in the Newton basis.
A = [one]
for j in range(1, 17):
    tails = list(partitions(j, j))
    def count(s):
        return sum(dimension((s-j,) + tail)**2 for tail in tails)
    diff = [count(s) for s in range(2*j, 4*j+1)]
    p, basis = zero, one
    for k in range(2*j+1):
        p += basis.mul_ground(Rational(diff[0], factorial(k)))
        basis *= X - (2*j+k)
        diff = [b-a for a, b in zip(diff, diff[1:])]
    assert p.degree() == 2*j and p.LC() == Rational(1, factorial(j))
    assert p.eval(4*j+1) == count(4*j+1)
    A.append(p)

left = [p.compose(X-1) for p in A]
for c in (1, 2, 4):
    right = [p.compose(c*X+1) for p in A]
    base = [p.compose(c*X) for p in A]
    root_counts, upper_gaps, endpoint_values = [], [], []
    positive_terms = total_terms = 0
    for r in range(2, 17):
        L = 2*r+1
        D = sum((left[i]*right[r-i] - A[i]*base[r-i]
                 for i in range(r+1)), zero)
        assert D.degree() == 2*r - (2 if c == 1 else 1)
        shifted = D.compose(X+L).all_coeffs()
        total_terms += len(shifted)
        positive_terms += sum(1 for a in shifted if a > 0)
        endpoint_values.append((D.eval(L), r))

        Z = D.clear_denoms(convert=True)[1].primitive()[1]
        roots = Z.intervals(eps=Rational(1, 8))
        root_counts.append(sum(mult for _, mult in roots))
        if roots:
            upper_gaps.append((L-max(b for (a,b), mult in roots), r))

        # Between consecutive roots the sign is constant. These integers
        # sample every such interval containing an admissible integer.
        probes = {L}
        for (a, b), mult in roots:
            probes.update(range(int(floor(a))-1, int(ceiling(b))+2))
        for t in sorted(t for t in probes if t >= L):
            value = D.eval(t)
            if value < 0:
                print("WITNESS m,n,r,d,coefficient:",
                      t, c*t, r, (1+c)*t-r, value)
        if r == 2:
            print("c =", c, "r = 2: D(5+t), descending coefficients:", shifted)
    print("c =", c, "real root counts with multiplicity, r=2..16:", root_counts)
    print("minimum (L - upper endpoint of largest root, r):",
          min(upper_gaps, default=None))
    print("strictly positive translated coefficients:", positive_terms, "/", total_terms)
    print("minimum (D(2r+1), r):", min(endpoint_values))
```
