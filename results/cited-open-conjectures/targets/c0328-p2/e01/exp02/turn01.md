```python
from functools import cache

@cache
def gaussian(r, s, K):
    p = [1] + [0] * K
    for i in range(1, r + 1):
        for j in range(i, K + 1):
            p[j] += p[j - i]
        for j in range(K, s + i - 1, -1):
            p[j] -= p[j - s - i]
    return p

def direct(t, h):
    k = 6*t - h
    A, B = (gaussian(r, s, 6*t) for r, s in ((4, 3*t), (3, 4*t)))
    return A[k-1] - B[k-1], A[k] - B[k]

def H_table(r, K):
    p = [1] + [0] * K
    for i in range(2, r + 1):
        for j in range(i, K + 1):
            p[j] += p[j-i]
    return p

H = {r: H_table(r, 6*43) for r in (3, 4)}

def gains(t, h):
    k = 6*t - h
    def gain(r, s):
        return H[r][k] - sum(H[r][k-s-i] for i in range(1, r+1) if k >= s+i)
    return gain(4, 3*t), gain(3, 4*t)

def f(t, h):
    a, b = gains(t, h)
    return a - b

def witness(t, h):
    before, after = direct(t, h)
    print("COUNTEREXAMPLE (a,b,c,d), k, D[k-1], D[k]:",
          (3, 4, 3*t, 4*t), 6*t-h, before, after)
    assert after < before

print("Small cases: t, number of ranks, minimum gain, offsets attaining zero")
for t in range(2, 8):
    vals = {}
    for h in range(min(12, 6*t-1) + 1):
        before, after = direct(t, h)
        vals[h] = after - before
        assert vals[h] == f(t, h)
        if vals[h] < 0:
            witness(t, h)
    print(t, len(vals), min(vals.values()), [h for h, v in vals.items() if v == 0])

# For n >= 0, H_r(n) is polynomial of degree <= 2 on each residue mod 12:
# all denominator poles are twelfth roots of unity of multiplicity <= 3.
# At t >= 8 all shifted indices are nonnegative, so three values fix a ray.
print("Large cases: h, minimum over rays, distinct step-12 slopes, second differences")
rays = {}
for h in range(13):
    minima, slopes, curvatures = [], set(), set()
    for b in range(8, 20):
        v = [f(b + 12*j, h) for j in range(3)]
        A, B, C = v[0], v[1]-v[0], v[2]-2*v[1]+v[0]
        rays[h, b] = A, B, C
        def p(j):
            return A + j*B + (j*(j-1)//2)*C
        if C < 0 or (C == 0 and B < 0):
            j = 1
            while p(j) >= 0:
                j *= 2
            witness(b + 12*j, h)
            minima.append(float("-inf"))
        else:
            j = max(0, -(B // C)) if C else 0
            minima.append(p(j))
            if p(j) < 0:
                witness(b + 12*j, h)
        slopes.add(B)
        curvatures.add(C)
    print(h, min(minima), sorted(slopes), sorted(curvatures))

# Try a shorter exact certificate: affine formulas on the two parity classes.
# Verify each against all three determining values on every covered ray.
print("Parity certificate: h, (intercept,slope) at t=8+2j and at t=9+2j")
for h in range(13):
    pairs = [(f(e, h), f(e+2, h)-f(e, h)) for e in (8, 9)]
    ok = True
    for b in range(8, 20):
        A, B, C = rays[h, b]
        a, s = pairs[b % 2]
        e = 8 + b % 2
        ok &= (A == a + s*((b-e)//2) and B == 6*s and C == 0)
    print(h, pairs if ok else "requires step-12 certificate")

print("Individual Gaussian gains at h=1, small cases and all determining points:",
      sorted({gains(t, 1) for t in range(2, 44)}))
```
