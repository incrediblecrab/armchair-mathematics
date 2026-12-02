```python
from itertools import combinations
from math import prod
import sympy as sp
from sympy.polys.fields import field

def profiles(t, one, char2):
    u = t*(one+t)/(one-t)
    v = -(one+t)/(one-t)
    a = (one+t)/(one+one+t)
    b = -t/(one+t)
    h = (one+t)/(t-one)
    yield (one, t, -one-t)
    yield (one, t, u, v)
    yield (a, -a, one, t, -one-t)
    yield (one, -one, t, -t, b, -b)
    yield (one, -one, one, -one, t, h-t, -h)
    if char2:
        yield (one,)*8
    else:
        a = (one+t)/(one+one)
        yield (a, -a, one, t, -a, a, u, v)

def matching_sums(e, one):
    n = len(e)
    return tuple(
        sum((prod((e[i] for i in I), start=one)
             for I in combinations(range(n), j)
             if all((i+1) % n not in I for i in I)), one-one)
        for j in range(1, n//2+1)
    )

def make_type(e, one):
    n = len(e)
    w = [one]
    for x in e[:-1]:
        w.append(one/(x*w[-1]))
    c = -e[-1]*w[-1]*w[0]
    assert n % 2 or c == one
    if n % 2:
        return w + [-(s/c if i % 2 == 0 else s*c) for i, s in enumerate(w)]
    return w + [-s for s in w]

def endpoints(alpha, k, zero):
    # Starting with the zero edge, solve (1) at each prescribed new color.
    l = [zero]*(k+1)
    r = [zero]*(k+1)
    for dx, dy in zip(alpha[::2], alpha[1::2]):
        l[0] += dx
        for i in range(2, k+1):
            rhs = r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]
            l[i] = rhs-r[i]
            if i == 2:
                l[1] = l[2]
        r[0] += dy
        for i in range(2, k+1):
            rhs = r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]
            r[i] = rhs-l[i]
    return l, r

Q, t = field("t", sp.QQ)
F2t, s = field("s", sp.GF(2))
F5 = sp.GF(5)
for label, par, one, char2 in [
    ("Q(t)", t, Q.one, False),
    ("F2(s)", s, F2t.one, True),
    ("F5, t=2", F5(2), F5.one, False),
]:
    for e in profiles(par, one, char2):
        n = len(e)
        k = 2*n-4
        zero = one-one
        assert all(x != zero for x in e)
        sums = matching_sums(e, one)
        alpha = make_type(e, one)
        assert all(x != zero for x in alpha)
        l, r = endpoints(alpha, k, zero)
        print(label, "n =", n, "S =", tuple(map(str, sums)),
              "nonzero final coordinates (left,right) =",
              (sum(x != zero for x in l), sum(x != zero for x in r)))
        if label == "Q(t)":
            X = t.as_expr()
            factors = sp.Poly(1, X)
            for x in e:
                num, den = sp.fraction(x.as_expr())
                factors *= sp.Poly(num*den, X)
            print("  excluded parameter polynomial:",
                  sp.factor(factors.sqf_part().monic().as_expr()))
        if label == "F5, t=2" and n == 7:
            print("  (k,q)=(10,5) type:", tuple(map(int, alpha)))
```
