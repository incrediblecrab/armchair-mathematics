```python
from itertools import product

A = (1, 3, 8, 3, 1)

def conv(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out

def compute(a, b, c, u, v):
    n, W = a + b + c, a + b*u + c*v
    H = [0] * n
    for k in range(W):
        age, rem = divmod(a*k + b*((k*u) % W) + c*((k*v) % W), W)
        assert rem == 0
        H[age] += 1
    assert H == H[::-1] and sum(H) == W and min(H) > 0
    B = []
    prev = 0
    for h in H[:-1]:
        prev = h - prev
        B.append(prev)
    assert conv(B, (1, 1)) == H
    return H, B, conv(A, B)

tested = negative_B = zero_cases = negative_cases = zero_degrees = 0
best_hit = None
lowest_B = None
for a, b, c in product(range(1, 13), repeat=3):
    n = a + b + c
    if n % 2:
        continue
    for u in range(2, 30):
        for v in range(u + 1, 31):
            W = a + b*u + c*v
            if W > 360 or W % u or W % v:
                continue
            p = (a, b, c, u, v)
            H, B, T = compute(*p)
            tested += 1
            negative_B += min(B) < 0
            negative_cases += min(T) < 0
            zeros = T.count(0)
            zero_cases += zeros > 0
            zero_degrees += zeros
            key = (n + 2, W, p)
            if zeros and (best_hit is None or key < best_hit):
                best_hit = key
            if lowest_B is None or (min(B), key) < lowest_B:
                lowest_B = (min(B), key)

print("bounded grid:", dict(tested=tested, negative_B=negative_B,
      exact_zero_cases=zero_cases, exact_zero_degrees=zero_degrees,
      negative_trivial_cases=negative_cases))
print("lowest B coefficient, (dimension, W, parameters):", lowest_B)

def certificate(label, p):
    H, B, T = compute(*p)
    identity = conv(H, (1, 5, 5, 1))
    sigma = conv(B, (1, 0, 6, 0, 1))
    assert [x+y for x, y in zip(identity, sigma, strict=True)] == [2*z for z in T]
    print(label, "(a,b,c,u,v) =", p, "dimension =", len(T)-1)
    print("H, ascending =", H)
    for i, z in enumerate(T):
        if z == 0:
            terms = [x * B[i-j] if 0 <= i-j < len(B) else 0 for j, x in enumerate(A)]
            assert sum(terms) == 0 and identity[i] > 0
            print("degree, five summands, identity, involution:", i, terms, identity[i], sigma[i])

if best_hit is not None:
    certificate("smallest bounded hit by (dimension,W,parameters)", best_hit[2])
certificate("specified extension beyond the ones cutoff", (30, 1, 1, 2, 8))
```
