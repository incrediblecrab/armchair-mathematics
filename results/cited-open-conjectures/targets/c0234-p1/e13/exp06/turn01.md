```python
from itertools import zip_longest

# Encode a+b*r as a+19*b, with 0 <= a,b < 19 and r^2=5*r-1.
def enc(a, b):
    return a % 19 + 19 * (b % 19)

def add(x, y):
    return enc(x % 19 + y % 19, x // 19 + y // 19)

def sub(x, y):
    return enc(x % 19 - y % 19, x // 19 - y // 19)

def mul(x, y):
    a, b = x % 19, x // 19
    c, d = y % 19, y // 19
    return enc(a*c - b*d, a*d + b*c + 5*b*d)

def inv(x):
    a, b = x % 19, x // 19
    t = pow((a*a + 5*a*b + b*b) % 19, -1, 19)
    return enc((a + 5*b)*t, -b*t)

assert all((a*a - 5*a + 1) % 19 for a in range(19))
assert all(mul(x, inv(x)) == 1 for x in range(1, 361))

def transfer_trace(weights):
    def plus(f, g):
        return [add(a, b) for a, b in zip_longest(f, g, fillvalue=0)]
    A, B, C, D = [1], [], [], [1]
    for z in weights:
        A, B, C, D = (plus([0] + A, B), [mul(z, a) for a in A],
                      plus([0] + C, D), [mul(z, c) for c in C])
    return {i: a for i, a in enumerate(plus(A, D)) if a}

u = (13, 15, 6, 15, 10)
Z = [z for v in u for z in ((14-v) % 19, v, 1, 3, 1)]
r = enc(0, 1)
s, x = inv(r), inv(sub(r, 1))
x1 = x
orbit, weights = [], []
for i, z in enumerate(Z, 1):
    if x in (0, 18):
        print("Forbidden orbit entry at index", i, "encoded value", x)
        break
    orbit.append(x)
    weights.extend((sub(18, x), x, 1))
    x = sub(18, mul(mul(s, z), inv(x)))
print("s, x1, orbit, next x:", s, x1, orbit, x)
print("Seed trace:", transfer_trace(Z))

if len(orbit) == 25 and x == x1:
    tr = transfer_trace(weights)
    print("Tripled trace (degree: encoded coefficient):", tr)
    w = [1]
    for z in weights[:-1]:
        w.append(inv(mul(z, w[-1])))
    h = mul(weights[-1], w[-1])
    word = w + [mul(v, inv(h) if i % 2 else h) for i, v in enumerate(w, 1)]
    print("h, half:", h, w)
    assert len(word) == 150 and all(word)

    k = 146
    L, R = [0]*(k+1), [0]*(k+1)
    seen = [set(), set()]
    def rhs(i):
        return mul(R[0], L[i-2]) if i % 4 in (2, 3) else mul(L[0], R[i-2])

    for j, v in enumerate(word):
        side = j % 2
        moving, fixed = (L, R) if side == 0 else (R, L)
        seen[side].add(tuple(moving))
        moving[0] = add(moving[0], v)
        for i in range(2, k+1):
            moving[i] = sub(rhs(i), fixed[i])
            if i == 2 and side == 0:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all(add(L[i], R[i]) == rhs(i) for i in range(2, k+1))
    print("Final nonzero coordinates (index, encoded value), left and right:",
          [[(i, a) for i, a in enumerate(V) if a] for V in (L, R)])
    for d in (146, 145):
        print("k, distinct vertices per part, zero-edge return:", d,
              [len({v[:d+1] for v in part}) for part in seen],
              not any(L[:d+1]) and not any(R[:d+1]))
else:
    print("Specified orbit failed: no legal cyclic triple from this fixed point.")
```
