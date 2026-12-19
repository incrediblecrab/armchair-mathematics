```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
from math import gcd, isqrt

def dot(u, v):
    return sum(x*y for x, y in zip(u, v))

def add(u, t, v):
    return tuple(x+t*y for x, y in zip(u, v))

def scale(t, u):
    return tuple(t*x for x in u)

def bezout(j, k):
    if k == 0:
        return j, 1, 0
    g, r, s = bezout(k, j % k)
    return g, s, r-(j//k)*s

def reduced_plane(a):
    i, j, k = a
    g, r, s = bezout(j, k)
    u, v = (0, k//g, -j//g), (g, -i*r, -i*s)
    if sum(u) % 2:
        if sum(v) % 2:
            v = add(v, -1, u)
        u = scale(2, u)
    elif sum(v) % 2:
        v = scale(2, v)
    while True:
        if dot(v, v) < dot(u, u):
            u, v = v, u
        h, d = dot(u, u), dot(u, v)
        if 2*abs(d) <= h:
            break
        v = add(v, -((2*d+h)//(2*h)), u)
    if dot(u, v) < 0:
        v = scale(-1, v)
    A, B, C = dot(u, u)//2, dot(u, v), dot(v, v)//2
    D = B*B-4*A*C
    index = 1 if all(x % 2 for x in a) else 2
    assert D == -index**2*dot(a, a)
    assert dot(a, u) == dot(a, v) == sum(u)%2 == sum(v)%2 == 0
    assert gcd(A, B, C) == 1 and 0 <= B <= A <= C
    return (A, B, C), u, v, D

@cache
def classes(D):
    out = []
    for A in range(1, isqrt((-D)//3)+1):
        for B in range(-A, A+1):
            C, rem = divmod(B*B-D, 4*A)
            if rem or C < A or gcd(A, B, C) != 1:
                continue
            if B < 0 and (-B == A or A == C):
                continue
            out.append((A, B, C))
    return out

signs = list(product((1, -1), repeat=3))
forms = defaultdict(list)
primitive = admissible = signed_normals = 0
for a in combinations_with_replacement(range(isqrt(500)+1), 3):
    if dot(a, a) > 500 or gcd(*a) != 1:
        continue
    primitive += 1
    if any(dot(a, s) % 5 == 0 for s in signs):
        continue
    admissible += 1
    from math import factorial, prod
    signed_normals += (6//prod(factorial(k) for k in Counter(a).values())
                       * 2**sum(x != 0 for x in a))
    Q, u, v, D = reduced_plane(a)
    assert Q in classes(D)
    forms[D].append((Q, a, u, v))

# By the principal genus theorem there is one proper class per genus
# iff every class equals its inverse. The boundary cases below are
# exactly the ambiguous reduced primitive positive definite forms.
single = sorted((D for D in forms if all(
    B == 0 or abs(B) == A or A == C for A, B, C in classes(D))), reverse=True)
print("primitive normal orbits, admissible orbits, admissible signed normals:",
      primitive, admissible, signed_normals)
print("distinct discriminants, distinct GL2 forms:",
      len(forms), sum(len({x[0] for x in rows}) for rows in forms.values()))
print("one-class-per-genus discriminants:", single)
print("D | proper class number | plane orbits | (Q, normal, basis_u, basis_v) per distinct Q")
for D in single:
    reps = {}
    for Q, a, u, v in forms[D]:
        reps.setdefault(Q, (a, u, v))
    print(D, len(classes(D)), len(forms[D]),
          [(Q, *reps[Q]) for Q in sorted(reps)])
```
