```python
from fractions import Fraction
from math import gcd, isqrt
from sympy import integer_nthroot

LIMIT = 10**35
degrees = (4, 5, 7, 11)
squarefree = [t for t in range(2, 2001)
              if all(t % (j*j) for j in range(2, isqrt(t) + 1))]

def convergents(rad, s, cutoff):
    bits = 2 * cutoff.bit_length() + 64
    while True:
        H = 1 << bits
        scaled = rad << (bits * s)
        L = int(integer_nthroot(scaled, s)[0])
        assert L**s < scaled < (L+1)**s
        a, b, c, e = L, H, L+1, H
        h0, h1, v0, v1 = 0, 1, 1, 0
        out = []
        while b and e:
            x, r = divmod(a, b)
            y, z = divmod(c, e)
            if x != y:
                break
            h, v = x*h1 + h0, x*v1 + v0
            if v > cutoff:
                return out
            out.append((h, v))
            h0, h1, v0, v1 = h1, h, v1, v
            a, b, c, e = b, r, e, z
        bits *= 2

def record(table, key, score, obj):
    if key not in table or score > table[key][0]:
        table[key] = (score, obj)

global_best = {}
print("counts: pairs, source convergents, inspected transforms, target convergents,"
      " min-numerator wins, max-numerator wins", flush=True)
print("object: (s,t,k,u,v,p,q,d,M,P)", flush=True)
for s in degrees:
    counts = [0]*6
    best = {}
    for t in squarefree:
        k = t**(s-1)
        if k <= 5000:
            continue
        counts[0] += 1
        source = convergents(t, s, LIMIT)
        counts[1] += len(source)
        candidates = [(u, v) for u, v in source if u % t == 0 and u//t >= 2]
        counts[2] += len(candidates)
        if not candidates:
            continue
        targets = set(convergents(k, s, max(u//t for u, v in candidates)))
        for u, v in candidates:
            p, q = v, u//t
            assert gcd(p, k*q) == 1
            A, T = p**s, k*q**s
            d, M = A-T, min(A, T)
            assert d and t*d == t*v**s - u**s
            P = abs(d)*p*k*q
            R = Fraction(M**2, P**3)
            obj = (s, t, k, u, v, p, q, d, M, P)
            record(best, "all transforms", R, obj)
            if (p, q) not in targets:
                assert R <= 1, ("arithmetic win not a target convergent", obj)
                continue
            counts[3] += 1
            C = Fraction(max(A, T)**2, P**3)
            counts[4] += R > 1
            counts[5] += C > 1
            record(best, "admissible R", R, obj)
            record(best, "admissible max-term ratio", C, obj)
    print("degree", s, "counts", counts, flush=True)
    for key, (score, obj) in best.items():
        print(key, str(score), obj, flush=True)
        record(global_best, key, score, obj)

print("GLOBAL")
for key, (score, obj) in global_best.items():
    print(key, str(score), obj)
```
