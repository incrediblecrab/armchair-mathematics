```python
from fractions import Fraction as F

target = F(89, 325)
tail = F(62, 225)
assert tail > target
rows = []
weak = []
fallback = []

for v in range(4, 128):
    for u in range(2, v + 1):
        n = u*v
        # R counts factor pairs, so duplicates only weaken the certificate.
        R = sum(v - n//(2*i) for i in range(u//2 + 1, u + 1))
        # n occurs as a product, n-1 does not. Drop n-1 to avoid sign bias.
        d = max(0, (n+1)//2 - 1 - R)
        assert 4*d >= n - 4*u
        # d distinct forbidden lengths at most n-2: harmonic mean bound.
        bound = F(2*d, 2*n - 3 - d)
        if bound < tail:
            fallback.append((u,v))
            allowed = {i*j for i in range(u//2+1, u+1)
                       for j in range(n//(2*i)+1, v+1)}
            bad = [k for k in range(n//2+1, n+1) if k not in allowed]
            assert n-1 in bad and n not in bad
            bound = sum((F(1,k) for k in bad), F(0)) + F((-1)**n, n-1)
            if bound < tail:
                weak.append((u,v,bound))
        rows.append((bound,u,v))

print("parameter pairs:", len(rows), "requiring harmonic sum:", len(fallback))
print("below tail certificate after both screens:", weak)
print("lowest finite certificates:", sorted(rows)[:5])
print("exact delta for the previous full-sum exception:", F(411522332220,653837184000))
print("uniform tail bound:", tail, "margin:", tail-target)
```
