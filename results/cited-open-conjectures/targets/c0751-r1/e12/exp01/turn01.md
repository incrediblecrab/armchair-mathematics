```python
from collections import Counter, defaultdict
from sympy import primerange

def coeffs(p, terms):
    a = defaultdict(int)
    for exponent, coefficient in terms:
        a[exponent % p] += coefficient
    return tuple(sorted((e, n) for e, n in a.items() if n))

def control(p, T):
    I = sorted({i*i % p for i in range(p)})
    k = T - 1
    levels = defaultdict(list)
    for i in I:
        # A = 2*sqrt(-1) <P,v>; B = 2 <P,d cross v>.
        A = coeffs(p, [(1-i, 1), (i-1, -1), (i, 1), (-i, -1)])
        for t in range(T):
            B = coeffs(p, [(1-i, k), (i-1, k), (i, -k), (-i, -k),
                           (1, 2*t), (-1, 2*t), (0, -4*t)])
            # Both coefficient sums are zero. Since Phi_p = 1+...+X^(p-1),
            # these sparse keys test equality at zeta exactly. Transcendence
            # of pi makes equality of the two keys equivalent to equal u-levels.
            levels[A, B].append((i, t))
    collisions = [group for group in levels.values() if len(group) > 1]
    assert collisions == [[(0, 0), (1, k)]], (p, T, collisions[:4])
    assert len(levels) == len(I)*T - 1
    return len(levels)

for p in primerange(79, 256):
    if p % 16 != 15:
        continue
    degrees = Counter()
    for h in range(2, p-1):
        H = {(h-1-2*j) % p for j in range(h)}
        assert (3*sum(e*e for e in H) - h*(h*h-1)) % p == 0
        # The conjugate exponent sets have equal size, so their sums at
        # zeta agree iff the sets are identical.
        stab = [a for a in range(1, p) if all(a*e % p in H for e in H)]
        assert stab == [1, p-1], (p, h, stab)
        degrees[(p-1)//len(stab)] += 1
    print("p =", p, "degree: number of h =", dict(degrees),
          "T: exact m(u) =", {T: control(p, T) for T in (2, 3, 16, 65)})
```
