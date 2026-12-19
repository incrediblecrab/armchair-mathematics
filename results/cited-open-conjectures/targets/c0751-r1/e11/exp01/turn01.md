```python
from itertools import product
from collections import Counter

# A tuple is a linear form in independent, strictly positive real variables.
def add(x, y):
    return tuple(a + b for a, b in zip(x, y))

def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))

def scale(n, x):
    return tuple(n * a for a in x)

def lt(x, y):
    return x != y and all(a <= b for a, b in zip(x, y))

def mult(A, B):
    C = set()
    for x in A:
        for y in B:
            C ^= {add(x, y)}
    return C

def dil(n, A):
    return {scale(n, x) for x in A}

# E=D/2 as a support, so D=E^2 as a mask. Let e,f be the
# first positive exponents of E,F. In FD=(F union E)^[3],
# if f != 2e the first positive term on the left cannot cancel.
# These parametrizations cover each entire strict inequality cone.
for case, e, f in [
    ("f<2e", (1, 1), (2, 0)),
    ("f>2e", (1, 0), (2, 1)),
]:
    d = scale(2, e)
    first = f if lt(f, d) else d
    assert lt(first, scale(3, f)) and lt(first, scale(3, e))
    print(case, "impossible: unmatched exponent", first)
print("Forced at both ends by reflection: first gap of F = twice first gap of E.")

# Write E={0,e1,...,e5,h}. If e1 or e5 is omitted from J=E\F,
# it must belong to F, contradicting the corresponding first-gap test.
# Otherwise min J=a=e1, max J=b=e5=h-a by the extreme autocorrelation.
#
# Write J=X^a K, K supported on {0,p,p+s,p+s+r}, with p,s,r>0.
# A=DK, C=K^[3]; bars reverse in each mask's own width.
# The proposed R is P/Q, where
# P=C (X^(2a) barC + barA), Q=A barC + barA C.
# The cleared equation is
# X^(2a) C Q (P^[3]+Q^[3]) = A P Q^[3].
# P,A,C have constant term 1; Q has constant term 0. Thus if
# q=val(Q) is finite the two lowest exponents are 2a+q and 3q:
# q=a is necessary. Q=0 is invalid (B=B* would force B=1).
#
# Through exponent a, D and barD can both be replaced by 1:
# their first positive exponent is 2a. Thus compute Q through a
# using K barK^[3] + barK K^[3]. Partition by ALL weak orders
# of a,p,r. The positive middle gap s remains unrestricted.
orders = [t for t in product(range(3), repeat=3)
          if set(t) == set(range(max(t) + 1))]
assert len(orders) == 13

for omitted in range(1, 6):
    if omitted in (1, 5):
        print(f"omit e{omitted}: excluded by endpoint gap; survivors=0")
        continue
    stats = Counter()
    for order in orders:
        levels = max(order) + 1
        z = (0,) * (levels + 1)
        s = (0,) * levels + (1,)
        a, p, r = [tuple(int(i <= j) for i in range(levels)) + (0,)
                   for j in order]
        width = add(add(p, s), r)
        K = {z, p, add(p, s), width}
        barK = {sub(width, x) for x in K}
        Qlow = mult(K, dil(3, barK)) ^ mult(barK, dil(3, K))
        if not Qlow:
            stats["no term through a"] += 1
            continue
        lead = tuple(map(min, zip(*Qlow)))
        assert lead in Qlow  # a genuine minimum on the entire open cone
        if lt(lead, a):
            stats["val(Q)<a"] += 1
        elif lt(a, lead):
            stats["no term through a"] += 1
        else:
            assert lead == a
            # The first-gap computation places 2a and h-2a in F.
            # p=a places 2a in J; r=a places h-2a in J.
            if p == a:
                stats["2a in both F and J"] += 1
            elif r == a:
                stats["h-2a in both F and J"] += 1
            else:
                stats["survivor"] += 1
    assert sum(stats.values()) == 13
    print(f"omit e{omitted}: {dict(sorted(stats.items()))}; survivors={stats['survivor']}")
```
